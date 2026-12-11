import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Rabin Irreducibility, Dedekind Frobenius Cycle Types, and `S_16` Generation

This file provides 100% kernel-checked polynomial arithmetic over `ZMod p`,
Rabin's irreducibility criterion, Gauss's lemma lifting irreducibility from `ZMod p` to `ℚ`,
Dedekind's Frobenius theorem extracting Galois permutations from modular factorizations via
Mathlib's `IsArithFrobAt.exists_of_isInvariant`, and the group-theoretic criterion proving
that cycle types `(16)`, `(1, 15)`, and `(1, 2, 13)` generate `Equiv.Perm (Fin 16)`.
-/

namespace RealIPT2.Galois

open Polynomial

/-!
## Part 1: Pure Kernel `List ℕ` Polynomial Arithmetic mod `p` and Rabin's Criterion
-/

/-- Interpret a coefficient list `[c_0, c_1, ...]` as a polynomial in `(ZMod p)[X]`. -/
noncomputable def toZModPoly (p : ℕ) : List ℕ → Polynomial (ZMod p)
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * toZModPoly p cs

@[simp] lemma toZModPoly_nil (p : ℕ) : toZModPoly p [] = 0 := rfl
@[simp] lemma toZModPoly_cons (p c : ℕ) (cs : List ℕ) :
    toZModPoly p (c :: cs) = C (c : ZMod p) + X * toZModPoly p cs := rfl

lemma toZModPoly_coeff (p : ℕ) (cs : List ℕ) (k : ℕ) :
    (toZModPoly p cs).coeff k = (cs.getD k 0 : ZMod p) := by
  induction cs generalizing k with
  | nil => simp [List.getD]
  | cons c cs ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k => simp [List.getD, ih]

lemma toZModPoly_natDegree_lt (p : ℕ) (cs : List ℕ) (d : ℕ) (hlen : cs.length ≤ d) :
    ∀ k ≥ d, (toZModPoly p cs).coeff k = 0 := by
  intro k hk
  rw [toZModPoly_coeff]
  have hnone : cs[k]? = none := List.getElem?_eq_none (le_trans hlen hk)
  simp [List.getD, hnone]

/-- Computable equality check modulo `p` on coefficient lists. -/
def polyEqModAux (p : ℕ) (a b : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => ((a.getD k 0) % p == (b.getD k 0) % p) && polyEqModAux p a b k

def polyEqMod (p : ℕ) (a b : List ℕ) : Bool :=
  polyEqModAux p a b (max a.length b.length)

lemma polyEqModAux_spec (p : ℕ) (a b : List ℕ) (n : ℕ)
    (h : polyEqModAux p a b n = true) :
    ∀ k < n, (a.getD k 0 : ZMod p) = (b.getD k 0 : ZMod p) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [polyEqModAux, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    by_cases hkn : k = n
    · subst hkn
      rw [← ZMod.natCast_mod (a.getD k 0) p, ← ZMod.natCast_mod (b.getD k 0) p, h.1]
    · exact ih h.2 k (by omega)

theorem toZModPoly_eq_of_polyEqMod (p : ℕ) (a b : List ℕ) (h : polyEqMod p a b = true) :
    toZModPoly p a = toZModPoly p b := by
  ext k
  rw [toZModPoly_coeff, toZModPoly_coeff]
  by_cases hk : k < max a.length b.length
  · exact polyEqModAux_spec p a b _ h k hk
  · have ha : a[k]? = none := List.getElem?_eq_none (le_trans (le_max_left _ _) (not_lt.mp hk))
    have hb : b[k]? = none := List.getElem?_eq_none (le_trans (le_max_right _ _) (not_lt.mp hk))
    simp [List.getD, ha, hb]

/-- Computable addition mod `p`. -/
def polyAddMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (· % p)
  | a, [] => a.map (· % p)
  | x :: xs, y :: ys => ((x + y) % p) :: polyAddMod p xs ys

lemma toZModPoly_map_mod (p : ℕ) (a : List ℕ) :
    toZModPoly p (a.map (· % p)) = toZModPoly p a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, toZModPoly_cons, ZMod.natCast_mod, ih]

lemma toZModPoly_addMod (p : ℕ) (a b : List ℕ) :
    toZModPoly p (polyAddMod p a b) = toZModPoly p a + toZModPoly p b := by
  induction a generalizing b with
  | nil => simp [polyAddMod, toZModPoly_map_mod]
  | cons x xs ih =>
    cases b with
    | nil => simp [polyAddMod, toZModPoly_map_mod]
    | cons y ys =>
      simp only [polyAddMod, toZModPoly_cons, ZMod.natCast_mod, Nat.cast_add, map_add, ih]
      ring

/-- Computable subtraction mod `p` (for `p > 0`). -/
def polySubMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (fun y => (p - y % p) % p)
  | a, [] => a.map (· % p)
  | x :: xs, y :: ys => ((x % p + p - y % p) % p) :: polySubMod p xs ys

lemma zmod_sub_nat (p x y : ℕ) (hp : 0 < p) :
    (((x % p + p - y % p) % p : ℕ) : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  have hy : y % p ≤ x % p + p := le_trans (Nat.le_of_lt (Nat.mod_lt y hp)) (Nat.le_add_left _ _)
  rw [ZMod.natCast_mod, Nat.cast_sub hy, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self]
  ring

lemma toZModPoly_subMod (p : ℕ) (hp : 0 < p) (a b : List ℕ) :
    toZModPoly p (polySubMod p a b) = toZModPoly p a - toZModPoly p b := by
  induction a generalizing b with
  | nil =>
    simp only [polySubMod, toZModPoly_nil, zero_sub]
    induction b with
    | nil => simp
    | cons y ys ihb =>
      simp only [List.map_cons, toZModPoly_cons, ihb]
      have h0 : (((p - y % p) % p : ℕ) : ZMod p) = - (y : ZMod p) := by
        simpa using zmod_sub_nat p 0 y hp
      rw [h0, map_neg]
      ring
  | cons x xs ih =>
    cases b with
    | nil => simp [polySubMod, toZModPoly_map_mod]
    | cons y ys =>
      simp only [polySubMod, toZModPoly_cons, zmod_sub_nat p x y hp, map_sub, ih]
      ring

/-- Computable scalar multiplication mod `p`. -/
def polyScaleMod (p c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (c * x) % p)

lemma toZModPoly_scaleMod (p c : ℕ) (a : List ℕ) :
    toZModPoly p (polyScaleMod p c a) = C (c : ZMod p) * toZModPoly p a := by
  induction a with
  | nil => simp [polyScaleMod]
  | cons x xs ih =>
    simp only [polyScaleMod, List.map_cons, toZModPoly_cons, ZMod.natCast_mod,
      Nat.cast_mul, map_mul] at ih ⊢
    rw [ih]
    ring

/-- Computable multiplication mod `p`. -/
def polyMulMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: cs, b => polyAddMod p (polyScaleMod p c b) (0 :: polyMulMod p cs b)

lemma toZModPoly_mulMod (p : ℕ) (a b : List ℕ) :
    toZModPoly p (polyMulMod p a b) = toZModPoly p a * toZModPoly p b := by
  induction a with
  | nil => simp [polyMulMod]
  | cons c cs ih =>
    simp only [polyMulMod, toZModPoly_addMod, toZModPoly_scaleMod, toZModPoly_cons,
      Nat.cast_zero, map_zero, zero_add, ih]
    ring

/-- Single Horner reduction step `(c + X * acc) mod (X^d + mTail)` over `ZMod p`. -/
def polyShiftAddRem (p d : ℕ) (mTail : List ℕ) (c : ℕ) (acc : List ℕ) : List ℕ :=
  let shifted := (c % p) :: acc
  let lead := shifted.getD d 0 % p
  if lead == 0 then shifted.take d
  else (polySubMod p (shifted.take d) (polyScaleMod p lead mTail)).take d

lemma list_take_split (p d : ℕ) (l : List ℕ) (hlen : l.length ≤ d + 1) :
    toZModPoly p l = toZModPoly p (l.take d) + C (l.getD d 0 : ZMod p) * X ^ d := by
  ext k
  rw [coeff_add, coeff_C_mul_X_pow, toZModPoly_coeff, toZModPoly_coeff]
  by_cases hkd : k < d
  · have hne : k ≠ d := ne_of_lt hkd
    simp only [hne, ite_false, add_zero]
    rw [List.getD, List.getD, List.getElem?_take_of_lt hkd]
  · by_cases hke : k = d
    · subst hke
      have hnone : (l.take k)[k]? = none := List.getElem?_eq_none (List.length_take_le k l)
      simp [List.getD]
    · have hgt : d < k := lt_of_le_of_ne (not_lt.mp hkd) (Ne.symm hke)
      have hl : l[k]? = none := List.getElem?_eq_none (by omega)
      have ht : (l.take d)[k]? = none := List.getElem?_eq_none (le_trans (List.length_take_le d l) (le_of_lt hgt))
      simp [List.getD, hl, ht, hke]

lemma polyShiftAddRem_length_le (p d : ℕ) (mTail : List ℕ) (c : ℕ) (acc : List ℕ) :
    (polyShiftAddRem p d mTail c acc).length ≤ d := by
  unfold polyShiftAddRem
  dsimp only
  split_ifs <;> exact List.length_take_le _ _

lemma polyShiftAddRem_spec (p d : ℕ) (hp : 0 < p) (mTail : List ℕ) (hmTail : mTail.length ≤ d)
    (c : ℕ) (acc : List ℕ) (hacc : acc.length ≤ d) :
    (X ^ d + toZModPoly p mTail) ∣
      (C (c : ZMod p) + X * toZModPoly p acc) -
        toZModPoly p (polyShiftAddRem p d mTail c acc) := by
  set shifted := (c % p) :: acc
  have hlen : shifted.length ≤ d + 1 := by simp [shifted]; omega
  have hsh : toZModPoly p shifted = C (c : ZMod p) + X * toZModPoly p acc := by
    simp [shifted, ZMod.natCast_mod]
  have hsplit := list_take_split p d shifted hlen
  set lead := shifted.getD d 0 % p
  have hleadZ : (lead : ZMod p) = (shifted.getD d 0 : ZMod p) := ZMod.natCast_mod _ p
  unfold polyShiftAddRem
  dsimp only
  by_cases hl0 : (lead == 0) = true
  · rw [if_pos hl0]
    have hlead0 : (shifted.getD d 0 : ZMod p) = 0 := by
      rw [← hleadZ]; simp [beq_iff_eq.mp hl0]
    rw [← hsh, hsplit, hlead0, map_zero, zero_mul, add_zero, sub_self]
    exact dvd_zero _
  · rw [if_neg hl0]
    have hsub_len : (polySubMod p (shifted.take d) (polyScaleMod p lead mTail)).length ≤ d := by
      have hlen_sub : ∀ a b : List ℕ, (polySubMod p a b).length ≤ max a.length b.length := by
        intro a; induction a with
        | nil => intro b; simp [polySubMod]
        | cons x xs ih =>
          intro b; cases b with
          | nil => simp [polySubMod]
          | cons y ys =>
            simp only [polySubMod, List.length_cons]
            have := ih ys; omega
      have h1 := hlen_sub (shifted.take d) (polyScaleMod p lead mTail)
      have h2 : (shifted.take d).length ≤ d := List.length_take_le d shifted
      have h3 : (polyScaleMod p lead mTail).length ≤ d := by simp [polyScaleMod, hmTail]
      omega
    have htake : (polySubMod p (shifted.take d) (polyScaleMod p lead mTail)).take d =
        polySubMod p (shifted.take d) (polyScaleMod p lead mTail) :=
      List.take_of_length_le hsub_len
    rw [htake, toZModPoly_subMod p hp, toZModPoly_scaleMod, hleadZ, ← hsh, hsplit]
    refine ⟨C (shifted.getD d 0 : ZMod p), ?_⟩
    ring

/-- Horner remainder of `a` modulo the monic degree-`d` polynomial `X^d + toZModPoly p mTail`. -/
def polyRemMonic (p d : ℕ) (mTail : List ℕ) (a : List ℕ) : List ℕ :=
  a.foldr (polyShiftAddRem p d mTail) []

lemma polyRemMonic_length_le (p d : ℕ) (mTail a : List ℕ) :
    (polyRemMonic p d mTail a).length ≤ d := by
  cases a with
  | nil => simp [polyRemMonic]
  | cons c cs => exact polyShiftAddRem_length_le p d mTail c _

lemma polyRemMonic_spec (p d : ℕ) (hp : 0 < p) (mTail : List ℕ) (hmTail : mTail.length ≤ d)
    (a : List ℕ) :
    (X ^ d + toZModPoly p mTail) ∣ toZModPoly p a - toZModPoly p (polyRemMonic p d mTail a) := by
  induction a with
  | nil => simp [polyRemMonic]
  | cons c cs ih =>
    have hfold : polyRemMonic p d mTail (c :: cs) =
        polyShiftAddRem p d mTail c (polyRemMonic p d mTail cs) := rfl
    rw [hfold, toZModPoly_cons]
    have hstep := polyShiftAddRem_spec p d hp mTail hmTail c (polyRemMonic p d mTail cs)
      (polyRemMonic_length_le p d mTail cs)
    have hmul : (X ^ d + toZModPoly p mTail) ∣
        X * (toZModPoly p cs - toZModPoly p (polyRemMonic p d mTail cs)) :=
      dvd_mul_of_dvd_right ih X
    have hsum := dvd_add hmul hstep
    convert hsum using 1
    ring

/-- Computable modular multiplication `(a * b) mod (X^d + mTail)`. -/
def polyMulRem (p d : ℕ) (mTail a b : List ℕ) : List ℕ :=
  polyRemMonic p d mTail (polyMulMod p a b)

lemma polyMulRem_spec (p d : ℕ) (hp : 0 < p) (mTail : List ℕ) (hmTail : mTail.length ≤ d)
    (a b : List ℕ) :
    (X ^ d + toZModPoly p mTail) ∣
      toZModPoly p a * toZModPoly p b - toZModPoly p (polyMulRem p d mTail a b) := by
  rw [← toZModPoly_mulMod]
  exact polyRemMonic_spec p d hp mTail hmTail (polyMulMod p a b)

/-- Structurally recursive binary exponentiation `base^e mod (X^d + mTail)` with explicit fuel. -/
def polyPowModFuel (p d : ℕ) (mTail base : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => polyRemMonic p d mTail [1]
  | fuel + 1, e =>
    if e == 0 then polyRemMonic p d mTail [1]
    else
      let half := polyPowModFuel p d mTail base fuel (e / 2)
      let sq := polyMulRem p d mTail half half
      if e % 2 == 0 then sq else polyMulRem p d mTail base sq

lemma polyPowModFuel_spec (p d : ℕ) (hp : 0 < p) (mTail : List ℕ) (hmTail : mTail.length ≤ d)
    (base : List ℕ) (fuel e : ℕ) (he : e < 2 ^ fuel) :
    (X ^ d + toZModPoly p mTail) ∣
      (toZModPoly p base) ^ e - toZModPoly p (polyPowModFuel p d mTail base fuel e) := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp only [polyPowModFuel, pow_zero]
    have h1 : toZModPoly p [1] = (1 : Polynomial (ZMod p)) := by simp
    rw [← h1]
    exact polyRemMonic_spec p d hp mTail hmTail [1]
  | succ fuel ih =>
    unfold polyPowModFuel
    by_cases h0 : (e == 0) = true
    · rw [if_pos h0]
      have he0 : e = 0 := beq_iff_eq.mp h0
      subst he0
      simp only [pow_zero]
      have h1 : toZModPoly p [1] = (1 : Polynomial (ZMod p)) := by simp
      rw [← h1]
      exact polyRemMonic_spec p d hp mTail hmTail [1]
    · rw [if_neg h0]
      dsimp only
      have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      have hhalf := ih (e / 2) hlt
      set r := polyPowModFuel p d mTail base fuel (e / 2)
      have hsq_rem := polyMulRem_spec p d hp mTail hmTail r r
      have hsq_dvd : (X ^ d + toZModPoly p mTail) ∣
          (toZModPoly p base) ^ (e / 2 + e / 2) - toZModPoly p (polyMulRem p d mTail r r) := by
        have hd1 : (X ^ d + toZModPoly p mTail) ∣
            ((toZModPoly p base) ^ (e / 2) + toZModPoly p r) *
              ((toZModPoly p base) ^ (e / 2) - toZModPoly p r) :=
          dvd_mul_of_dvd_right hhalf _
        have hsum := dvd_add hd1 hsq_rem
        rw [pow_add]
        convert hsum using 1
        ring
      by_cases heven : (e % 2 == 0) = true
      · rw [if_pos heven]
        have heq : e / 2 + e / 2 = e := by
          have := beq_iff_eq.mp heven; omega
        rwa [heq] at hsq_dvd
      · rw [if_neg heven]
        have heq : e / 2 + e / 2 + 1 = e := by
          have : e % 2 ≠ 0 := fun h => heven (beq_iff_eq.mpr h)
          omega
        set sq := polyMulRem p d mTail r r
        have hmul_rem := polyMulRem_spec p d hp mTail hmTail base sq
        have hd2 : (X ^ d + toZModPoly p mTail) ∣
            toZModPoly p base * ((toZModPoly p base) ^ (e / 2 + e / 2) - toZModPoly p sq) :=
          dvd_mul_of_dvd_right hsq_dvd _
        have hsum := dvd_add hd2 hmul_rem
        rw [← heq, pow_succ']
        convert hsum using 1
        ring

lemma polyPowModFuel_step {p d : ℕ} [hp : Fact p.Prime] {mTail : List ℕ} (hmTail : mTail.length ≤ d)
    (fuel : ℕ) (hfuel : p < 2 ^ fuel) (r1 : List ℕ)
    (heq : polyEqMod p (polyPowModFuel p d mTail [0, 1] fuel p) r1 = true) :
    (X ^ d + toZModPoly p mTail) ∣ X ^ (p ^ 1) - toZModPoly p r1 := by
  have hspec := polyPowModFuel_spec p d hp.out.pos mTail hmTail [0, 1] fuel p hfuel
  have hX : toZModPoly p [0, 1] = X := by simp
  have hr : toZModPoly p (polyPowModFuel p d mTail [0, 1] fuel p) = toZModPoly p r1 :=
    toZModPoly_eq_of_polyEqMod p _ _ heq
  rw [hX, hr] at hspec
  rwa [pow_one]

/-- Computable Horner modular composition `a(b(X)) mod (X^d + mTail)`. -/
def polyCompMod (p d : ℕ) (mTail a b : List ℕ) : List ℕ :=
  a.foldr (fun c acc => polyRemMonic p d mTail (polyAddMod p [c] (polyMulMod p acc b))) []

lemma polyCompMod_spec (p d : ℕ) (hp : 0 < p) (mTail : List ℕ) (hmTail : mTail.length ≤ d)
    (a b : List ℕ) :
    (X ^ d + toZModPoly p mTail) ∣
      (toZModPoly p a).comp (toZModPoly p b) - toZModPoly p (polyCompMod p d mTail a b) := by
  induction a with
  | nil => simp [polyCompMod]
  | cons c cs ih =>
    have hfold : polyCompMod p d mTail (c :: cs) b =
        polyRemMonic p d mTail (polyAddMod p [c] (polyMulMod p (polyCompMod p d mTail cs b) b)) := rfl
    rw [hfold, toZModPoly_cons, add_comp, C_comp, mul_comp, X_comp]
    set acc := polyCompMod p d mTail cs b
    have hrem := polyRemMonic_spec p d hp mTail hmTail (polyAddMod p [c] (polyMulMod p acc b))
    rw [toZModPoly_addMod, toZModPoly_mulMod] at hrem
    have hmul : (X ^ d + toZModPoly p mTail) ∣
        toZModPoly p b * ((toZModPoly p cs).comp (toZModPoly p b) - toZModPoly p acc) :=
      dvd_mul_of_dvd_right ih _
    have hsum := dvd_add hmul hrem
    have hc : toZModPoly p [c] = C (c : ZMod p) := by simp
    rw [hc] at hsum
    convert hsum using 1
    ring

/-- Polynomial congruence under composition: `m ∣ u - v → m ∣ f.comp u - f.comp v`. -/
lemma dvd_comp_sub_comp {R : Type*} [CommRing R] {m u v : Polynomial R}
    (h : m ∣ u - v) (f : Polynomial R) : m ∣ f.comp u - f.comp v := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp]
    have hsum := dvd_add hp hq
    convert hsum using 1; ring
  | monomial n a =>
    simp only [monomial_comp]
    have hpow : m ∣ u ^ n - v ^ n := dvd_trans h (sub_dvd_pow_sub_pow u v n)
    have hmul := dvd_mul_of_dvd_right hpow (C a)
    convert hmul using 1; ring

/-- Frobenius power of a polynomial over `ZMod p`: `f ^ (p ^ l) = f.comp (X ^ (p ^ l))`. -/
lemma zmod_poly_pow_prime_pow {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (l : ℕ) :
    f ^ (p ^ l) = f.comp (X ^ (p ^ l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, pow_mul, ih]
    -- Prove `g ^ p = g.comp (X ^ p)` for all `g : Polynomial (ZMod p)`
    have h1 : ∀ g : Polynomial (ZMod p), g ^ p = g.comp (X ^ p) := by
      intro g
      induction g using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [add_pow_char, ha, hb, add_comp]
      | monomial n c =>
        rw [monomial_comp, C_mul_X_pow_eq_monomial.symm, mul_pow, ← map_pow,
          ZMod.pow_card c, ← pow_mul, mul_comm n p, pow_mul]
    rw [h1, comp_assoc, X_pow_comp, ← pow_mul, mul_comm p, ← pow_succ]

/-- Frobenius composition step: if `h ∣ X^(p^k) - r_k` and `h ∣ X^(p^l) - r_l`, then
`h ∣ X^(p^(k+l)) - polyCompMod p d mTail r_k r_l`. -/
lemma frob_comp_step {p d : ℕ} [hp : Fact p.Prime] {mTail : List ℕ} (hmTail : mTail.length ≤ d)
    {k l : ℕ} {rk rl : List ℕ}
    (hk : (X ^ d + toZModPoly p mTail) ∣ X ^ (p ^ k) - toZModPoly p rk)
    (hl : (X ^ d + toZModPoly p mTail) ∣ X ^ (p ^ l) - toZModPoly p rl) :
    (X ^ d + toZModPoly p mTail) ∣
      X ^ (p ^ (k + l)) - toZModPoly p (polyCompMod p d mTail rk rl) := by
  set h := X ^ d + toZModPoly p mTail
  have h1 : h ∣ (X ^ (p ^ k) - toZModPoly p rk) ^ (p ^ l) :=
    dvd_pow hk (pow_ne_zero l hp.out.ne_zero)
  rw [zmod_poly_pow_prime_pow, sub_comp, X_pow_comp, ← pow_mul, ← pow_add] at h1
  have h2 : h ∣ (toZModPoly p rk).comp (X ^ (p ^ l)) -
      (toZModPoly p rk).comp (toZModPoly p rl) :=
    dvd_comp_sub_comp hl (toZModPoly p rk)
  have h3 := polyCompMod_spec p d hp.out.pos mTail hmTail rk rl
  have hsum := dvd_add (dvd_add h1 h2) h3
  convert hsum using 1
  ring

lemma polyMulRem_step {p d : ℕ} [hp : Fact p.Prime] {mTail : List ℕ} (hmTail : mTail.length ≤ d)
    {a b c : ℕ} {ra rb rab : List ℕ}
    (ha : (X ^ d + toZModPoly p mTail) ∣ X ^ a - toZModPoly p ra)
    (hb : (X ^ d + toZModPoly p mTail) ∣ X ^ b - toZModPoly p rb)
    (hab : a + b = c)
    (heq : polyEqMod p (polyMulRem p d mTail ra rb) rab = true) :
    (X ^ d + toZModPoly p mTail) ∣ X ^ c - toZModPoly p rab := by
  subst hab
  have h1 : (X ^ d + toZModPoly p mTail) ∣ X ^ a * (X ^ b - toZModPoly p rb) :=
    dvd_mul_of_dvd_right hb _
  have h2 : (X ^ d + toZModPoly p mTail) ∣ toZModPoly p rb * (X ^ a - toZModPoly p ra) :=
    dvd_mul_of_dvd_right ha _
  have h3 := polyMulRem_spec p d hp.out.pos mTail hmTail ra rb
  rw [toZModPoly_eq_of_polyEqMod p _ _ heq] at h3
  have hsum := dvd_add (dvd_add h1 h2) h3
  rw [pow_add]
  convert hsum using 1
  ring

/-- Single-step Frobenius composition using an explicit certified output list `rkl`. -/
lemma frob_comp_step_eq {p d : ℕ} [hp : Fact p.Prime] {mTail : List ℕ} (hmTail : mTail.length ≤ d)
    {k l n : ℕ} {rk rl rkl : List ℕ}
    (hk : (X ^ d + toZModPoly p mTail) ∣ X ^ (p ^ k) - toZModPoly p rk)
    (hl : (X ^ d + toZModPoly p mTail) ∣ X ^ (p ^ l) - toZModPoly p rl)
    (hkl : k + l = n)
    (heq : polyEqMod p (polyCompMod p d mTail rk rl) rkl = true) :
    (X ^ d + toZModPoly p mTail) ∣ X ^ (p ^ n) - toZModPoly p rkl := by
  subst hkl
  have h := frob_comp_step hmTail hk hl
  rwa [toZModPoly_eq_of_polyEqMod p _ _ heq] at h

/-- Quotient-certified modular multiplication step: `m ∣ X^a - ra`, `m ∣ X^b - rb`, and
`ra * rb ≡ q * m + rab (mod p)` imply `m ∣ X^(a+b) - rab` with shallow kernel depth. -/
lemma polyMul_mod_step {p : ℕ} {m : List ℕ}
    {a b c : ℕ} {ra rb q rab : List ℕ}
    (ha : toZModPoly p m ∣ X ^ a - toZModPoly p ra)
    (hb : toZModPoly p m ∣ X ^ b - toZModPoly p rb)
    (hab : a + b = c)
    (heq : polyEqMod p (polyMulMod p ra rb) (polyAddMod p (polyMulMod p q m) rab) = true) :
    toZModPoly p m ∣ X ^ c - toZModPoly p rab := by
  subst hab
  have h1 : toZModPoly p m ∣ X ^ a * (X ^ b - toZModPoly p rb) := dvd_mul_of_dvd_right hb _
  have h2 : toZModPoly p m ∣ toZModPoly p rb * (X ^ a - toZModPoly p ra) := dvd_mul_of_dvd_right ha _
  have h3 : toZModPoly p m ∣ toZModPoly p ra * toZModPoly p rb - toZModPoly p rab := by
    have hpoly := toZModPoly_eq_of_polyEqMod p _ _ heq
    rw [toZModPoly_mulMod, toZModPoly_addMod, toZModPoly_mulMod] at hpoly
    refine ⟨toZModPoly p q, ?_⟩
    rw [hpoly]; ring
  have hsum := dvd_add (dvd_add h1 h2) h3
  rw [pow_add]
  convert hsum using 1
  ring

/-- Shallow-depth boolean checker for quotient-certified Horner composition `a(b) ≡ r (mod m)`.
Each step `(acc_next, q)` certifies `c + acc_next * b ≡ q * m + acc_out (mod p)`. -/
def checkHornerComp (p : ℕ) (m b : List ℕ) :
    List ℕ → List (List ℕ × List ℕ) → List ℕ → Bool
  | [], [], acc_out => polyEqMod p acc_out []
  | c :: cs, (acc_next, q) :: rest, acc_out =>
    polyEqMod p (polyAddMod p [c] (polyMulMod p acc_next b))
      (polyAddMod p (polyMulMod p q m) acc_out) &&
    checkHornerComp p m b cs rest acc_next
  | _, _, _ => false

lemma checkHornerComp_spec (p : ℕ) (m b a : List ℕ)
    (steps : List (List ℕ × List ℕ)) (acc_out : List ℕ)
    (h : checkHornerComp p m b a steps acc_out = true) :
    toZModPoly p m ∣ (toZModPoly p a).comp (toZModPoly p b) - toZModPoly p acc_out := by
  induction a generalizing steps acc_out with
  | nil =>
    cases steps with
    | nil =>
      have h0 : toZModPoly p acc_out = 0 := by
        simpa using toZModPoly_eq_of_polyEqMod p acc_out [] h
      simp [h0]
    | cons _ _ => simp [checkHornerComp] at h
  | cons c cs ih =>
    cases steps with
    | nil => simp [checkHornerComp] at h
    | cons st rest =>
      rcases st with ⟨acc_next, q⟩
      simp only [checkHornerComp, Bool.and_eq_true] at h
      have hstep : toZModPoly p m ∣
          C (c : ZMod p) + toZModPoly p acc_next * toZModPoly p b - toZModPoly p acc_out := by
        have hpoly := toZModPoly_eq_of_polyEqMod p _ _ h.1
        rw [toZModPoly_addMod, toZModPoly_mulMod, toZModPoly_addMod, toZModPoly_mulMod] at hpoly
        have hc : toZModPoly p [c] = C (c : ZMod p) := by simp
        rw [hc] at hpoly
        refine ⟨toZModPoly p q, ?_⟩
        rw [hpoly]; ring
      have hrec := ih rest acc_next h.2
      have hmul : toZModPoly p m ∣
          toZModPoly p b * ((toZModPoly p cs).comp (toZModPoly p b) - toZModPoly p acc_next) :=
        dvd_mul_of_dvd_right hrec _
      have hsum := dvd_add hmul hstep
      rw [toZModPoly_cons, add_comp, C_comp, mul_comp, X_comp]
      convert hsum using 1
      ring

/-- Quotient-certified Frobenius composition step with shallow kernel recursion depth. -/
lemma frob_comp_step_cert {p : ℕ} {m : List ℕ} (hp : p.Prime)
    {k l n : ℕ} {rk rl rkl : List ℕ}
    (hk : toZModPoly p m ∣ X ^ (p ^ k) - toZModPoly p rk)
    (hl : toZModPoly p m ∣ X ^ (p ^ l) - toZModPoly p rl)
    (hkl : k + l = n)
    (steps : List (List ℕ × List ℕ))
    (hcert : checkHornerComp p m rl rk steps rkl = true) :
    toZModPoly p m ∣ X ^ (p ^ n) - toZModPoly p rkl := by
  have : Fact p.Prime := ⟨hp⟩
  subst hkl
  have h1 : toZModPoly p m ∣ (X ^ (p ^ k) - toZModPoly p rk) ^ (p ^ l) :=
    dvd_pow hk (pow_ne_zero l hp.ne_zero)
  rw [zmod_poly_pow_prime_pow, sub_comp, X_pow_comp, ← pow_mul, ← pow_add] at h1
  have h2 : toZModPoly p m ∣ (toZModPoly p rk).comp (X ^ (p ^ l)) -
      (toZModPoly p rk).comp (toZModPoly p rl) :=
    dvd_comp_sub_comp hl (toZModPoly p rk)
  have h3 := checkHornerComp_spec p m rl rk steps rkl hcert
  have hsum := dvd_add (dvd_add h1 h2) h3
  convert hsum using 1
  ring

/-- In a field of characteristic `p`, Frobenius `y ↦ y ^ p` is injective, so
`x ^ (p ^ a) = x` and `x ^ (p ^ b) = x` imply `x ^ (p ^ Nat.gcd a b) = x`. -/
lemma field_pow_prime_pow_gcd {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {x : K} {a b : ℕ} (ha : x ^ (p ^ a) = x) (hb : x ^ (p ^ b) = x) :
    x ^ (p ^ Nat.gcd a b) = x := by
  have hinj : ∀ k : ℕ, Function.Injective (fun y : K => y ^ (p ^ k)) := by
    intro k y z hyz
    dsimp only at hyz
    have hsub : (y - z) ^ (p ^ k) = 0 := by
      rw [sub_pow_char_pow, hyz, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  induction n : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using ha
    by_cases hle : a ≤ b
    · have hba : x ^ (p ^ (b - a)) = x := by
        apply hinj a
        dsimp only
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hle, hb, ha]
      rw [← Nat.gcd_sub_self_right hle]
      exact ih (a + (b - a)) (by omega) ha hba rfl
    · have hab : x ^ (p ^ (a - b)) = x := by
        apply hinj b
        dsimp only
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_not_ge hle), ha, hb]
      rw [Nat.gcd_comm, ← Nat.gcd_sub_self_right (le_of_not_ge hle), Nat.gcd_comm]
      exact ih ((a - b) + b) (by omega) hab hb rfl

private lemma natDegree_pos_of_irreducible_field {K : Type*} [Field K] {f : Polynomial K}
    (hf : Irreducible f) : 0 < f.natDegree := by
  by_contra h0
  have hd : f.natDegree = 0 := Nat.eq_zero_of_not_pos h0
  have hfc : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : f.coeff 0 ≠ 0 := fun h => hf.ne_zero (by rw [hfc, h, map_zero])
  exact hf.not_isUnit (by rw [hfc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))

/-- **Rabin's Irreducibility Criterion** over `ZMod p`:
A monic polynomial `h ∈ (ZMod p)[X]` of degree `d ≥ 1` is irreducible if `h ∣ X^(p^d) - X`
and `IsCoprime h (X^(p^(d / q)) - X)` for every prime divisor `q` of `d`. -/
theorem irreducible_of_rabin {p d : ℕ} {h : Polynomial (ZMod p)} (hp : p.Prime)
    (hmon : h.Monic) (hdeg : h.natDegree = d) (hd : 1 ≤ d)
    (hdvd : h ∣ X ^ (p ^ d) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ d → IsCoprime h (X ^ (p ^ (d / q)) - X)) :
    Irreducible h := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra hnot
  have hne0 : h ≠ 0 := hmon.ne_zero
  have hnotunit : ¬ IsUnit h := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  -- Extract a monic irreducible factor `g ∣ h` with `1 ≤ g.natDegree < d`
  obtain ⟨g₀, hg₀_irr, hg₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hne0
  let g : Polynomial (ZMod p) := C (g₀.leadingCoeff)⁻¹ * g₀
  have hlc_ne : g₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg₀_irr.ne_zero
  have hunit_inv : IsUnit (C (g₀.leadingCoeff)⁻¹) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne))
  have hg_mon : g.Monic := by
    rw [Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
  have hg_irr : Irreducible g := by
    have hassoc : Associated g₀ g := ⟨hunit_inv.unit, by simp [g, mul_comm]⟩
    exact hassoc.irreducible hg₀_irr
  have hg_dvd : g ∣ h := by
    rcases hg₀_dvd with ⟨c, hc⟩
    refine ⟨C g₀.leadingCoeff * c, ?_⟩
    rw [hc]
    have hinv : C (g₀.leadingCoeff)⁻¹ * C g₀.leadingCoeff = (1 : Polynomial (ZMod p)) := by
      rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one]
    calc
      g₀ * c = 1 * (g₀ * c) := (one_mul _).symm
      _ = (C (g₀.leadingCoeff)⁻¹ * C g₀.leadingCoeff) * (g₀ * c) := by rw [hinv]
      _ = g * (C g₀.leadingCoeff * c) := by simp only [g]; ring
  set k := g.natDegree
  have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (natDegree_pos_of_irreducible_field hg_irr)
  have hk_lt : k < d := by
    have hk_le : k ≤ d := hdeg ▸ Polynomial.natDegree_le_of_dvd hg_dvd hne0
    by_contra hge
    have hkd : k = d := le_antisymm hk_le (not_lt.mp hge)
    rcases hg_dvd with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun hc0 => hne0 (by simp [hc, hc0])
    have hc_deg : c.natDegree = 0 := by
      have h1 := Polynomial.natDegree_mul hg_mon.ne_zero hc_ne
      rw [← hc, hdeg] at h1
      change d = k + c.natDegree at h1
      omega
    have hc_unit : IsUnit c := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      have hlc : c.coeff 0 ≠ 0 := by
        intro h0; exact hc_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg, h0, map_zero])
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc)
    exact hnot (hc ▸ Associated.irreducible ⟨hc_unit.unit, by simp⟩ hg_irr)
  -- Work in the finite field `AdjoinRoot g` of cardinality `p^k`
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let pb := AdjoinRoot.powerBasis hg_mon.ne_zero
  have : CharP (AdjoinRoot g) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (AdjoinRoot g)).injective p
  let α : AdjoinRoot g := AdjoinRoot.root g
  have hfin : Module.finrank (ZMod p) (AdjoinRoot g) = k := by
    rw [pb.finrank]; rfl
  have : FiniteDimensional (ZMod p) (AdjoinRoot g) := pb.finite
  have : Finite (AdjoinRoot g) := Finite.of_equiv (Fin pb.dim → ZMod p) pb.basis.equivFun.symm.toEquiv
  let _ : Fintype (AdjoinRoot g) := Fintype.ofFinite (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = p ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := AdjoinRoot g), ZMod.card p, hfin]
  have hα_k : α ^ (p ^ k) = α := by
    rw [← hcard]; exact FiniteField.pow_card α
  have hα_d : α ^ (p ^ d) = α := by
    have h0 : Polynomial.aeval α ((X : Polynomial (ZMod p)) ^ (p ^ d) - X) = 0 := by
      rcases dvd_trans hg_dvd hdvd with ⟨q, hq⟩
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [sub_eq_zero] using h0
  set m := Nat.gcd k d
  have hα_m : α ^ (p ^ m) = α := field_pow_prime_pow_gcd hα_k hα_d
  have hm_dvd : m ∣ d := Nat.gcd_dvd_right k d
  have hm_lt : m < d := lt_of_le_of_lt (Nat.gcd_le_left d (by omega)) hk_lt
  have hquot_gt : 1 < d / m := by
    rcases hm_dvd with ⟨t, ht⟩
    have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left d (by omega)
    rw [ht, Nat.mul_div_cancel_left t hm_pos]
    by_contra hle; have ht1 : t ≤ 1 := not_lt.mp hle
    have : d ≤ m := by rw [ht]; nlinarith
    omega
  obtain ⟨q, hq_prime, hq_dvd_dm⟩ := Nat.exists_prime_and_dvd (ne_of_gt hquot_gt)
  have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_dm (Nat.div_dvd_of_dvd hm_dvd)
  have hm_dvd_dq : m ∣ d / q := by
    rcases hm_dvd with ⟨t, ht⟩
    rcases hq_dvd_dm with ⟨s, hs⟩
    have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left d (by omega)
    rw [ht, Nat.mul_div_cancel_left t hm_pos] at hs
    refine ⟨s, ?_⟩
    rw [ht, hs]
    have hq_pos : 0 < q := hq_prime.pos
    have : m * (q * s) = q * (m * s) := by ring
    rw [this, Nat.mul_div_cancel_left _ hq_pos]
  have hα_dq : α ^ (p ^ (d / q)) = α := by
    have hiter : ∀ s : ℕ, α ^ (p ^ (m * s)) = α := by
      intro s
      induction s with
      | zero => simp
      | succ s ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hα_m]
    rcases hm_dvd_dq with ⟨s, hs⟩
    rw [hs]
    exact hiter s
  have hg_dvd_dq : g ∣ X ^ (p ^ (d / q)) - X := by
    have h0 : AdjoinRoot.mk g (X ^ (p ^ (d / q)) - X) = 0 := by
      rw [← AdjoinRoot.aeval_eq]
      simpa [sub_eq_zero] using hα_dq
    exact (AdjoinRoot.mk_eq_zero).mp h0
  have hunit : IsUnit g := (hcop q hq_prime hq_dvd_d).isUnit_of_dvd' hg_dvd hg_dvd_dq
  exact hg_irr.not_isUnit hunit

/-- Helper to certify `IsCoprime h (X^(p^m) - X)` from `h ∣ X^(p^m) - r` and a pure-kernel
Bezout witness `u * h + w * (r - X) = 1`. -/
lemma isCoprime_of_bezout {p : ℕ} {h : Polynomial (ZMod p)}
    {m : ℕ} {r u w : List ℕ}
    (hr : h ∣ X ^ (p ^ m) - toZModPoly p r)
    (hbez : toZModPoly p u * h + toZModPoly p w * (toZModPoly p r - X) = 1) :
    IsCoprime h (X ^ (p ^ m) - X) := by
  rcases hr with ⟨q, hq⟩
  refine ⟨toZModPoly p u - toZModPoly p w * q, toZModPoly p w, ?_⟩
  calc
    (toZModPoly p u - toZModPoly p w * q) * h + toZModPoly p w * (X ^ (p ^ m) - X)
      = toZModPoly p u * h + toZModPoly p w * (X ^ (p ^ m) - h * q - X) := by ring
    _ = toZModPoly p u * h + toZModPoly p w * (toZModPoly p r - X) := by
          have : X ^ (p ^ m) - h * q = toZModPoly p r := by
            rw [← hq]; ring
          rw [this]
    _ = 1 := hbez

/-!
## Part 2: Gauss's Lemma Lifting Irreducibility from `ZMod p` to `ℚ`
-/

/-- If `g ∈ ℤ[X]` is monic and its reduction modulo a prime `p` is irreducible in `(ZMod p)[X]`,
then `g.map (Int.castRingHom ℚ)` is irreducible in `ℚ[X]`. -/
theorem irreducible_map_rat_of_mod_p {p : ℕ} [hp : Fact p.Prime] {g : Polynomial ℤ}
    (hmon : g.Monic) (hirr : Irreducible (g.map (Int.castRingHom (ZMod p)))) :
    Irreducible (g.map (Int.castRingHom ℚ)) := by
  have hirrZ : Irreducible g := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hirr.not_isUnit (hu.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
    · intro a b hab
      have hmap : g.map (Int.castRingHom (ZMod p)) =
          a.map (Int.castRingHom (ZMod p)) * b.map (Int.castRingHom (ZMod p)) := by
        rw [hab, Polynomial.map_mul]
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        have := congrArg Polynomial.leadingCoeff hab
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul] at this
        exact this.symm
      have ha_unit_lc : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨b.leadingCoeff, hlc⟩
      have hb_unit_lc : IsUnit b.leadingCoeff :=
        isUnit_iff_exists_inv.mpr ⟨a.leadingCoeff, by rw [mul_comm]; exact hlc⟩
      have ha_deg : (a.map (Int.castRingHom (ZMod p))).natDegree = a.natDegree := by
        refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ?_
        have hu : IsUnit ((Int.castRingHom (ZMod p)) a.leadingCoeff) := ha_unit_lc.map _
        exact hu.ne_zero
      have hb_deg : (b.map (Int.castRingHom (ZMod p))).natDegree = b.natDegree := by
        refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ?_
        have hu : IsUnit ((Int.castRingHom (ZMod p)) b.leadingCoeff) := hb_unit_lc.map _
        exact hu.ne_zero
      rcases hirr.isUnit_or_isUnit hmap with hau | hbu
      · left
        have h0 : a.natDegree = 0 := ha_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hau
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hlc0 : a.coeff 0 = a.leadingCoeff := by rw [Polynomial.leadingCoeff, h0]
        rw [hlc0]
        exact isUnit_C.mpr ha_unit_lc
      · right
        have h0 : b.natDegree = 0 := hb_deg ▸ Polynomial.natDegree_eq_zero_of_isUnit hbu
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hlc0 : b.coeff 0 = b.leadingCoeff := by rw [Polynomial.leadingCoeff, h0]
        rw [hlc0]
        exact isUnit_C.mpr hb_unit_lc
  exact (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
    hmon.isPrimitive).mp hirrZ

/-!
## Part 3: Dedekind's Frobenius Cycle-Type Theorem
-/

/-- Orbit size of a root `β` of a monic irreducible `h ∈ (ZMod p)[X]` of degree `d` under
the Frobenius map `y ↦ y ^ p` in a field `F` extending `ZMod p` equals `d`, and the
Frobenius orbit consists of all roots of `h` in `F`. -/
lemma frobenius_orbit_of_irreducible {p d : ℕ} [hp : Fact p.Prime] {F : Type*} [Field F]
    [CharP F p] [Algebra (ZMod p) F] {h : Polynomial (ZMod p)}
    (hmon : h.Monic) (hirr : Irreducible h) (hdeg : h.natDegree = d)
    (_hsplit : (h.map (algebraMap (ZMod p) F)).Splits)
    {β : F} (hβ : Polynomial.aeval β h = 0) :
    β ^ (p ^ d) = β ∧
    (∀ γ : F, Polynomial.aeval γ h = 0 → ∃ m < d, β ^ (p ^ m) = γ) ∧
    (∀ m : ℕ, 0 < m → m < d → β ^ (p ^ m) ≠ β) := by
  have hd_pos : 0 < d := hdeg ▸ natDegree_pos_of_irreducible_field hirr
  have haeval_pow : ∀ (P : Polynomial (ZMod p)) (m : ℕ),
      Polynomial.aeval (β ^ (p ^ m)) P = (Polynomial.aeval β P) ^ (p ^ m) := by
    intro P m
    induction P using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, add_pow_char_pow, ha, hb]
    | monomial k c =>
      simp only [aeval_monomial, mul_pow, ← map_pow, ZMod.pow_card_pow (n := m) c, ← pow_mul, mul_comm k]
  have hfrob_root : ∀ m : ℕ, Polynomial.aeval (β ^ (p ^ m)) h = 0 := by
    intro m
    rw [haeval_pow, hβ, zero_pow (pow_ne_zero m hp.out.ne_zero)]
  have hfin_roots : {γ : F | Polynomial.aeval γ h = 0}.Finite := by
    classical
    have hne : h.map (algebraMap (ZMod p) F) ≠ 0 :=
      Polynomial.map_monic_ne_zero hmon
    exact (Polynomial.roots (h.map (algebraMap (ZMod p) F))).toFinset.finite_toSet.subset
      fun γ hγ => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
          Polynomial.eval_map, ← Polynomial.aeval_def]
        exact hγ
  have hex_period : ∃ m : ℕ, 0 < m ∧ β ^ (p ^ m) = β := by
    by_contra hnone
    push Not at hnone
    have hinj : Function.Injective (fun m : ℕ => β ^ (p ^ m)) := by
      intro a b hab
      dsimp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (β ^ (p ^ (b - a)) - β) ^ (p ^ a) = 0 := by
          rw [sub_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt), hab, sub_self]
        exact hnone (b - a) (Nat.sub_pos_of_lt hlt) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
      · have hsub : (β ^ (p ^ (a - b)) - β) ^ (p ^ b) = 0 := by
          rw [sub_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hgt), hab, sub_self]
        exact hnone (a - b) (Nat.sub_pos_of_lt hgt) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
    exact hfin_roots.not_infinite (Set.infinite_range_of_injective hinj |>.mono (by
      rintro _ ⟨m, rfl⟩; exact hfrob_root m))
  classical
  let m₀ := Nat.find hex_period
  have hm₀_spec : 0 < m₀ ∧ β ^ (p ^ m₀) = β := Nat.find_spec hex_period
  have hm₀_min : ∀ m : ℕ, 0 < m → m < m₀ → β ^ (p ^ m) ≠ β :=
    fun m hm1 hm2 => fun heq => Nat.find_min hex_period hm2 ⟨hm1, heq⟩
  let qF : Polynomial F := ∏ j ∈ Finset.range m₀, (X - C (β ^ (p ^ j)))
  have hqF_mon : qF.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
  have hqF_deg : qF.natDegree = m₀ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hqF_frob : qF.map (frobenius F p) = qF := by
    dsimp only [qF]
    rw [Polynomial.map_prod]
    have hshift : ∀ j ∈ Finset.range m₀,
        (X - C (β ^ (p ^ j))).map (frobenius F p) = X - C (β ^ (p ^ (j + 1))) := by
      intro j _
      simp only [Polynomial.map_sub, map_X, map_C, frobenius_def, ← pow_mul, ← pow_succ]
    rw [Finset.prod_congr rfl hshift]
    have hm₀_eq : m₀ = (m₀ - 1) + 1 := (Nat.sub_add_cancel hm₀_spec.1).symm
    conv_lhs => rw [hm₀_eq, Finset.prod_range_succ]
    conv_rhs => rw [hm₀_eq, Finset.prod_range_succ']
    have hlast : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hm₀_spec.1
    rw [hlast, hm₀_spec.2, pow_zero, pow_one, mul_comm]
  have hrange_zmod : ∀ c : F, c ^ p = c → ∃ z : ZMod p, algebraMap (ZMod p) F z = c := by
    intro c hc
    let polyP : Polynomial F := X ^ p - X
    have hpolyP_ne : polyP ≠ 0 := by
      intro h0
      have hcp := congrArg (fun P => P.coeff p) h0
      simp only [polyP, coeff_sub, coeff_X_pow, if_true, coeff_X,
        if_neg (ne_of_lt hp.out.one_lt), coeff_zero, sub_zero] at hcp
      exact one_ne_zero hcp
    have hcard_le : polyP.roots.toFinset.card ≤ p := by
      calc
        polyP.roots.toFinset.card ≤ polyP.roots.card := Multiset.toFinset_card_le _
        _ ≤ polyP.natDegree := Polynomial.card_roots' _
        _ ≤ p := by
            have : polyP.natDegree ≤ max (X ^ p : Polynomial F).natDegree (X : Polynomial F).natDegree :=
              Polynomial.natDegree_sub_le _ _
            simp only [natDegree_X_pow, natDegree_X] at this
            exact le_trans this (max_le le_rfl (le_of_lt hp.out.one_lt))
    let img : Finset F := Finset.univ.image (algebraMap (ZMod p) F)
    have himg_card : img.card = p := by
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) F).injective,
        Finset.card_univ, ZMod.card p]
    have himg_sub : img ⊆ polyP.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, -, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpolyP_ne, Polynomial.IsRoot]
      simp only [polyP, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card z, sub_self]
    have heq_set : img = polyP.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hc_mem : c ∈ polyP.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpolyP_ne, Polynomial.IsRoot]
      simp only [polyP, eval_sub, eval_pow, eval_X, hc, sub_self]
    rw [← heq_set] at hc_mem
    rcases Finset.mem_image.mp hc_mem with ⟨z, -, hz⟩
    exact ⟨z, hz⟩
  have hcoeff_mem : ∀ k : ℕ, ∃ z : ZMod p, algebraMap (ZMod p) F z = qF.coeff k := by
    intro k
    apply hrange_zmod
    have hfk := congrArg (fun P => P.coeff k) hqF_frob
    simpa [Polynomial.coeff_map, frobenius_def] using hfk
  choose qcoeff hqcoeff using hcoeff_mem
  let q₀ : Polynomial (ZMod p) := ∑ k ∈ Finset.range (m₀ + 1), Polynomial.monomial k (qcoeff k)
  have hq₀_map : q₀.map (algebraMap (ZMod p) F) = qF := by
    ext k
    rw [Polynomial.coeff_map]
    simp only [q₀, Polynomial.finsetSum_coeff, coeff_monomial]
    by_cases hk : k < m₀ + 1
    · have hsum : (∑ x ∈ Finset.range (m₀ + 1), if x = k then qcoeff x else 0) = qcoeff k := by
        rw [Finset.sum_ite_eq']; simp [hk]
      rw [hsum, hqcoeff]
    · have hsum : (∑ x ∈ Finset.range (m₀ + 1), if x = k then qcoeff x else 0) = 0 := by
        rw [Finset.sum_ite_eq']; simp [hk]
      rw [hsum, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hq₀_deg : q₀.natDegree = m₀ := by
    rw [← hqF_deg, ← hq₀_map, Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) F).injective]
  have hq₀_root : Polynomial.aeval β q₀ = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq₀_map]
    simp only [qF, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hm₀_spec.1) (by simp)
  have hmin : minpoly (ZMod p) β = h :=
    (minpoly.eq_of_irreducible_of_monic hirr hβ hmon).symm
  have hdvd_q₀ : h ∣ q₀ := hmin ▸ minpoly.dvd (ZMod p) β hq₀_root
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.map_zero] at hq₀_map; exact hqF_mon.ne_zero hq₀_map.symm
  have hd_le_m₀ : d ≤ m₀ := hdeg ▸ hq₀_deg ▸ Polynomial.natDegree_le_of_dvd hdvd_q₀ hq₀_ne
  have hdist : ∀ j₁ j₂ : ℕ, j₁ < m₀ → j₂ < m₀ → β ^ (p ^ j₁) = β ^ (p ^ j₂) → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (β ^ (p ^ (j₂ - j₁)) - β) ^ (p ^ j₁) = 0 := by
        rw [sub_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt), heq, sub_self]
      exact hm₀_min (j₂ - j₁) (Nat.sub_pos_of_lt hlt) (by omega) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
    · have hsub : (β ^ (p ^ (j₁ - j₂)) - β) ^ (p ^ j₂) = 0 := by
        rw [sub_pow_char_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hgt), heq, sub_self]
      exact hm₀_min (j₁ - j₂) (Nat.sub_pos_of_lt hgt) (by omega) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub))
  have hqF_dvd_h : qF ∣ h.map (algebraMap (ZMod p) F) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ hne
      have hneβ : β ^ (p ^ j₁) ≠ β ^ (p ^ j₂) :=
        fun heq => hne (hdist j₁ j₂ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) heq)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hneβ))
    · intro j _
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hfrob_root j
  have hm₀_le_d : m₀ ≤ d := by
    have hne : h.map (algebraMap (ZMod p) F) ≠ 0 := Polynomial.map_monic_ne_zero hmon
    have h1 := Polynomial.natDegree_le_of_dvd hqF_dvd_h hne
    rw [hqF_deg, Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) F).injective, hdeg] at h1
    exact h1
  have hm₀_eq_d : m₀ = d := le_antisymm hm₀_le_d hd_le_m₀
  have hqF_eq_h : qF = h.map (algebraMap (ZMod p) F) := by
    rcases hqF_dvd_h with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 => (Polynomial.map_monic_ne_zero hmon) (by rw [hc, h0, mul_zero])
    have hc_deg : c.natDegree = 0 := by
      have h1 := Polynomial.natDegree_mul hqF_mon.ne_zero hc_ne
      rw [← hc, Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) F).injective,
        hdeg, hqF_deg, hm₀_eq_d] at h1
      omega
    have hlc : c.leadingCoeff = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hc
      rw [(hmon.map _).leadingCoeff, Polynomial.leadingCoeff_mul, hqF_mon.leadingCoeff, one_mul] at h1
      exact h1.symm
    have hc1 : c = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hc_deg]
      have hcoeff0 : c.coeff 0 = 1 := by rw [← hlc, Polynomial.leadingCoeff, hc_deg]
      rw [hcoeff0, map_one]
    rw [hc, hc1, mul_one]
  refine ⟨hm₀_eq_d ▸ hm₀_spec.2, ?_, ?_⟩
  · intro γ hγ
    have h0 : Polynomial.eval γ qF = 0 := by
      rw [hqF_eq_h, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hγ
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨j, hj, hj0⟩
    rw [Finset.mem_range, hm₀_eq_d] at hj
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj0
    exact ⟨j, hj, hj0.symm⟩
  · intro m hm1 hm2
    exact hm₀_min m hm1 (hm₀_eq_d.symm ▸ hm2)

/-- **Dedekind's Frobenius Theorem**:
Let `g ∈ ℤ[X]` be monic of degree `n` such that `g_ℚ` is separable and splits in a Galois
number field `L/ℚ` with roots indexed by `roots : Fin n ≃ g_ℚ.rootSet L`.
If modulo a prime `p`, `g mod p = ∏ k : Fin r, h k` where `h k ∈ (ZMod p)[X]` are pairwise
distinct monic irreducible polynomials of degrees `d k`, then there exists `σ : L ≃ₐ[ℚ] L`
whose induced permutation `π : Equiv.Perm (Fin n)` partitions `Fin n` into `r` orbits of
exact cardinalities `d 0, ..., d (r - 1)`, acting as a single `d k`-cycle on each orbit. -/
theorem exists_gal_frob_of_mod_p {n r p : ℕ} [hp : Fact p.Prime]
    {g : Polynomial ℤ} (hmon : g.Monic) (_hdeg : g.natDegree = n)
    {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hsep : (g.map (Int.castRingHom ℚ)).Separable)
    (hsplit : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).Splits)
    (roots : Fin n ≃ (g.map (Int.castRingHom ℚ)).rootSet L)
    {h : Fin r → Polynomial (ZMod p)} {d : Fin r → ℕ}
    (hh_mon : ∀ k, (h k).Monic)
    (hh_irr : ∀ k, Irreducible (h k))
    (hh_deg : ∀ k, (h k).natDegree = d k)
    (hh_inj : Function.Injective h)
    (hfac : g.map (Int.castRingHom (ZMod p)) = ∏ k : Fin r, h k) :
    ∃ (σ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin n)) (part : Fin n → Fin r),
      (∀ i : Fin n, σ (roots i).1 = (roots (π i)).1) ∧
      (∀ i : Fin n, part (π i) = part i) ∧
      (∀ k : Fin r, (Finset.univ.filter (fun i => part i = k)).card = d k) ∧
      (∀ k : Fin r, ∀ i : Fin n, part i = k → (π ^ (d k)) i = i) ∧
      (∀ k : Fin r, ∀ i j : Fin n, part i = k → part j = k → ∃ m < d k, (π ^ m) i = j) := by
  classical
  have : NumberField L := ⟨⟩
  let S := NumberField.RingOfIntegers L
  let _ : MulSemiringAction (L ≃ₐ[ℚ] L) S := IsIntegralClosure.MulSemiringAction ℤ ℚ L S
  have : Algebra.IsInvariant ℤ S (L ≃ₐ[ℚ] L) := Algebra.isInvariant_of_isGalois ℤ ℚ L S
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP_max : P.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
  obtain ⟨Q, hQ_max, hQ_over⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) P
    (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      have hz0 : z = 0 := FaithfulSMul.algebraMap_injective ℤ S (by simpa using hz)
      simp [hz0])
  have : Q.IsMaximal := hQ_max
  have : Q.IsPrime := hQ_max.isPrime
  have : Q.LiesOver P := ⟨hQ_over.symm⟩
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    have hp_mem : algebraMap ℤ S (p : ℤ) ∈ Q := by
      rw [← Ideal.mem_comap, hQ_over]
      exact Ideal.subset_span (Set.mem_singleton _)
    rw [hbot, Ideal.mem_bot] at hp_mem
    have hp0 : (p : L) = 0 := by
      have := congrArg (algebraMap S L) hp_mem
      simpa using this
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) hp0
  have : Finite (S ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hQ_ne_bot
  obtain ⟨σ, hσ_frob⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q
  have hunder : Q.under ℤ = P := hQ_over
  have hcard_P : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [hunder]
    have eZP : (ℤ ⧸ P) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    rw [Nat.card_congr eZP.toEquiv, Nat.card_eq_fintype_card, ZMod.card p]
  let F := S ⧸ Q
  let _ : Field F := Ideal.Quotient.field Q
  let red : S →+* F := Ideal.Quotient.mk Q
  have hred_frob : ∀ x : S, red (σ • x) = (red x) ^ p := by
    intro x
    have hx := hσ_frob x
    rw [hcard_P] at hx
    exact Ideal.Quotient.eq.mpr hx
  have hred_int_p : red (algebraMap ℤ S (p : ℤ)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hQ_over]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ : ZMod p →+* F := (Ideal.Quotient.lift P (red.comp (algebraMap ℤ S)) (fun z hz => by
    rw [Ideal.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    rw [RingHom.comp_apply, map_mul, map_mul, hred_int_p, zero_mul])).comp
    (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let _ : Algebra (ZMod p) F := φ.toAlgebra
  have hφ_int : ∀ z : ℤ, φ (z : ZMod p) = red (algebraMap ℤ S z) := by
    intro z
    have h1 : (Int.quotientSpanNatEquivZMod p).symm (z : ZMod p) = Ideal.Quotient.mk P z := by
      apply (Int.quotientSpanNatEquivZMod p).injective
      simp [Int.quotientSpanNatEquivZMod]
    dsimp only [φ]
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1]
    rfl
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  have hroot_int : ∀ i : Fin n, IsIntegral ℤ (roots i).1 := by
    intro i
    refine ⟨g, hmon, ?_⟩
    have hmem := (roots i).2
    rw [Polynomial.mem_rootSet] at hmem
    have heq : (algebraMap ℚ L).comp (Int.castRingHom ℚ) = algebraMap ℤ L := by
      ext z; simp
    have h0 := hmem.2
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, heq] at h0
    exact h0
  let αS : Fin n → S := fun i => ⟨(roots i).1, hroot_int i⟩
  have hσ_root : ∀ i : Fin n, σ (roots i).1 ∈ (g.map (Int.castRingHom ℚ)).rootSet L := by
    intro i
    have hmem := (roots i).2
    rw [Polynomial.mem_rootSet] at hmem ⊢
    refine ⟨hmem.1, ?_⟩
    have hcomm : Polynomial.aeval (σ (roots i).1) (g.map (Int.castRingHom ℚ)) =
        σ (Polynomial.aeval (roots i).1 (g.map (Int.castRingHom ℚ))) :=
      Polynomial.aeval_algHom_apply σ.toAlgHom (roots i).1 (g.map (Int.castRingHom ℚ))
    rw [hcomm, hmem.2, map_zero]
  let πFun : Fin n → Fin n := fun i => roots.symm ⟨σ (roots i).1, hσ_root i⟩
  have hπ_inj : Function.Injective πFun := by
    intro i j hij
    have h1 := congrArg (fun k => (roots k).1) hij
    simp only [πFun, Equiv.apply_symm_apply] at h1
    exact roots.injective (Subtype.ext (σ.injective h1))
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
  have hσ_π : ∀ i : Fin n, σ (roots i).1 = (roots (π i)).1 := by
    intro i
    change σ (roots i).1 = (roots (roots.symm ⟨σ (roots i).1, hσ_root i⟩)).1
    simp
  have hσ_αS : ∀ i : Fin n, σ • αS i = αS (π i) := by
    intro i
    apply Subtype.ext
    have hgal : algebraMap S L (σ • αS i) = σ (algebraMap S L (αS i)) :=
      algebraMap_galRestrict_apply ℤ σ (αS i)
    exact hgal.trans (hσ_π i)
  have hg_L_eq : g.map (algebraMap ℤ L) = ∏ i : Fin n, (X - C (roots i).1) := by
    have hmapQ : g.map (algebraMap ℤ L) = (g.map (Int.castRingHom ℚ)).map (algebraMap ℚ L) := by
      rw [Polynomial.map_map]; congr 1; ext z; simp
    rw [hmapQ]
    have hmonQ : (g.map (Int.castRingHom ℚ)).Monic := hmon.map _
    have hnd : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).roots.Nodup :=
      Polynomial.nodup_roots hsep.map
    have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hmonQ.map _)
      (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
    rw [← hprod]
    have hfinset : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).roots.toFinset =
        Finset.univ.image (fun i : Fin n => (roots i).1) := by
      ext x
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hmonQ),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem : x ∈ (g.map (Int.castRingHom ℚ)).rootSet L :=
          Polynomial.mem_rootSet.mpr ⟨Polynomial.map_monic_ne_zero hmon, hx⟩
        exact ⟨roots.symm ⟨x, hmem⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact (Polynomial.mem_rootSet.mp (roots i).2).2
    have hval : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).roots.toFinset.val =
        ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)).roots :=
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hnd)
    rw [← hval, ← Finset.prod_eq_multiset_prod, hfinset, Finset.prod_image]
    intro i _ j _ hij
    exact roots.injective (Subtype.ext hij)
  have hg_S_eq : g.map (algebraMap ℤ S) = ∏ i : Fin n, (X - C (αS i)) := by
    apply Polynomial.map_injective (algebraMap S L) (FaithfulSMul.algebraMap_injective S L)
    rw [Polynomial.map_map, Polynomial.map_prod]
    have hcomp : (algebraMap S L).comp (algebraMap ℤ S) = algebraMap ℤ L :=
      IsScalarTower.algebraMap_eq ℤ S L
    rw [hcomp, hg_L_eq]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  let β : Fin n → F := fun i => red (αS i)
  have hβ_frob : ∀ i : Fin n, β (π i) = (β i) ^ p := by
    intro i
    change red (αS (π i)) = (red (αS i)) ^ p
    rw [← hσ_αS i, hred_frob]
  have hg_F_eq : (g.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) F) =
      ∏ i : Fin n, (X - C (β i)) := by
    have h1 := congrArg (Polynomial.map red) hg_S_eq
    rw [Polynomial.map_map, Polynomial.map_prod] at h1
    have hcomp : red.comp (algebraMap ℤ S) = (algebraMap (ZMod p) F).comp (Int.castRingHom (ZMod p)) := by
      ext z; exact (hφ_int z).symm
    rw [hcomp, ← Polynomial.map_map] at h1
    rw [h1]
    refine Finset.prod_congr rfl fun i _ => by simp [β]
  have hcop_pair : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → IsCoprime (h k₁) (h k₂) := by
    intro k₁ k₂ hne
    refine (hh_irr k₁).coprime_iff_not_dvd.mpr fun hdvd => hne ?_
    have hassoc : Associated (h k₁) (h k₂) :=
      associated_of_dvd_dvd hdvd ((hh_irr k₁).dvd_symm (hh_irr k₂) hdvd)
    exact hh_inj (Polynomial.eq_of_monic_of_associated (hh_mon k₁) (hh_mon k₂) hassoc)
  have hfac_sep : (g.map (Int.castRingHom (ZMod p))).Separable := by
    rw [hfac]
    have hprod_sep : ∀ s : Finset (Fin r), (∏ k ∈ s, h k).Separable := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.separable_one]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine Polynomial.Separable.mul (PerfectField.separable_of_irreducible (hh_irr a)) ih ?_
        exact IsCoprime.prod_right fun b hb => hcop_pair a b (fun h0 => ha (h0 ▸ hb))
    exact hprod_sep Finset.univ
  have hβ_inj : Function.Injective β := by
    have hsepF : ((g.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) F)).Separable :=
      hfac_sep.map
    rw [hg_F_eq] at hsepF
    have hnd : (∏ i : Fin n, (X - C (β i))).roots.Nodup := Polynomial.nodup_roots hsepF
    have hroots_eq : (∏ i : Fin n, (X - C (β i))).roots = Finset.univ.val.map β := by
      rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    rw [hroots_eq] at hnd
    intro i j hij
    by_contra hne
    have hsub : ({i, j} : Finset (Fin n)).val ≤ Finset.univ.val :=
      Finset.val_le_iff.mpr (Finset.subset_univ _)
    have hmap : ({i, j} : Finset (Fin n)).val.map β ≤ Finset.univ.val.map β :=
      Multiset.map_le_map hsub
    have hc := Multiset.count_le_of_le (β i) hmap
    have hpair : ({i, j} : Finset (Fin n)).val = i ::ₘ j ::ₘ 0 := by
      simp [Finset.insert_val, hne]
    rw [hpair, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
      Multiset.count_cons_self, hij, Multiset.count_cons_self] at hc
    have hle1 := Multiset.nodup_iff_count_le_one.mp hnd (β j)
    omega
  have hex_part : ∀ i : Fin n, ∃ k : Fin r, Polynomial.aeval (β i) (h k) = 0 := by
    intro i
    have h0 : Polynomial.eval (β i) ((g.map (Int.castRingHom (ZMod p))).map (algebraMap (ZMod p) F)) = 0 := by
      rw [hg_F_eq, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [hfac, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨k, -, hk0⟩
    exact ⟨k, by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hk0⟩
  choose part hpart using hex_part
  have hh_split : ∀ k : Fin r, ((h k).map (algebraMap (ZMod p) F)).Splits := by
    intro k
    have hdvd : (h k).map (algebraMap (ZMod p) F) ∣ ∏ i : Fin n, (X - C (β i)) := by
      rw [← hg_F_eq, hfac, Polynomial.map_prod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    exact Polynomial.Splits.of_dvd
      (Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _)
      (Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _) hdvd
  have hpart_unique : ∀ i k, Polynomial.aeval (β i) (h k) = 0 → k = part i := by
    intro i k hk
    by_contra hne
    rcases hcop_pair k (part i) hne with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.aeval (β i)) huv
    simp [hk, hpart i] at h1
  refine ⟨σ, π, part, hσ_π, ?_, ?_, ?_, ?_⟩
  · intro i
    symm
    apply hpart_unique (π i) (part i)
    rw [hβ_frob i]
    have h1 : ∀ P : Polynomial (ZMod p), Polynomial.aeval ((β i) ^ p) P =
        (Polynomial.aeval (β i) P) ^ p := by
      intro P
      induction P using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, add_pow_char, ha, hb]
      | monomial m c =>
        simp only [aeval_monomial, mul_pow, ← map_pow, ZMod.pow_card c, ← pow_mul, mul_comm m p]
    rw [h1, hpart i, zero_pow hp.out.ne_zero]
  · intro k
    have hroots_card : ((h k).map (algebraMap (ZMod p) F)).roots.toFinset.card = d k := by
      have hsep_k : ((h k).map (algebraMap (ZMod p) F)).Separable :=
        (PerfectField.separable_of_irreducible (hh_irr k)).map
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep_k),
        ← Polynomial.Splits.natDegree_eq_card_roots (hh_split k),
        Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod p) F).injective, hh_deg k]
    rw [← hroots_card]
    have himg : (Finset.univ.filter (fun i => part i = k)).image β =
        ((h k).map (algebraMap (ZMod p) F)).roots.toFinset := by
      ext γ
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero (hh_mon k)),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      constructor
      · rintro ⟨i, rfl, rfl⟩; exact hpart i
      · intro hγ
        have hg0 : Polynomial.eval γ (∏ i : Fin n, (X - C (β i))) = 0 := by
          rw [← hg_F_eq, hfac, Polynomial.map_prod, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by
            rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hγ)
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hg0
        rcases hg0 with ⟨i, -, hi0⟩
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi0
        exact ⟨i, (hpart_unique i k (hi0 ▸ hγ)).symm, hi0.symm⟩
    rw [← himg, Finset.card_image_of_injective _ hβ_inj]
  · intro k i hi
    have hpow_β : ∀ m : ℕ, β ((π ^ m) i) = (β i) ^ (p ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hβ_frob, ih, ← pow_mul, ← pow_succ]
    apply hβ_inj
    rw [hpow_β]
    exact (frobenius_orbit_of_irreducible (hh_mon k) (hh_irr k) (hh_deg k) (hh_split k)
      (hi ▸ hpart i)).1
  · intro k i j hi hj
    have hpow_β : ∀ m : ℕ, β ((π ^ m) i) = (β i) ^ (p ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hβ_frob, ih, ← pow_mul, ← pow_succ]
    obtain ⟨m, hm, hβm⟩ := (frobenius_orbit_of_irreducible (hh_mon k) (hh_irr k) (hh_deg k)
      (hh_split k) (hi ▸ hpart i)).2.1 (β j) (hj ▸ hpart j)
    exact ⟨m, hm, hβ_inj (by rw [hpow_β, hβm])⟩

/-!
## Part 4: Group-Theoretic Generation of `Equiv.Perm (Fin 16)`
-/

/-- Any 2-transitive subgroup of `Equiv.Perm (Fin n)` containing a transposition equals `⊤`. -/
theorem perm_subgroup_eq_top_of_two_transitive_and_swap {n : ℕ}
    (H : Subgroup (Equiv.Perm (Fin n)))
    (h2tr : ∀ x₁ x₂ y₁ y₂ : Fin n, x₁ ≠ x₂ → y₁ ≠ y₂ → ∃ g ∈ H, g x₁ = y₁ ∧ g x₂ = y₂)
    {a b : Fin n} (hab : a ≠ b) (hswap : Equiv.swap a b ∈ H) :
    H = ⊤ := by
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, Subgroup.closure_le]
  intro τ hτ
  rcases hτ with ⟨x, y, hxy, rfl⟩
  obtain ⟨g, hg, hga, hgb⟩ := h2tr a b x y hab hxy
  have hconj : g * Equiv.swap a b * g⁻¹ = Equiv.swap x y := by
    apply Equiv.Perm.ext
    intro z
    by_cases hzx : z = x
    · subst hzx
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hga, g.symm_apply_apply,
        Equiv.swap_apply_left, hgb]
    · by_cases hzy : z = y
      · subst hzy
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hgb, g.symm_apply_apply,
          Equiv.swap_apply_right, hga]
      · have h1 : g.symm z ≠ a := fun h => hzx (by rw [← hga, ← h, g.apply_symm_apply])
        have h2 : g.symm z ≠ b := fun h => hzy (by rw [← hgb, ← h, g.apply_symm_apply])
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hzx hzy,
          g.apply_symm_apply]
  rw [← hconj]
  exact H.mul_mem (H.mul_mem hg hswap) (H.inv_mem hg)

/-- A subgroup of `Equiv.Perm (Fin 16)` containing permutations of orbit types
`[16]`, `[1, 15]`, and `[1, 2, 13]` equals `⊤`. -/
theorem perm_fin16_eq_top_of_16_15_13 (H : Subgroup (Equiv.Perm (Fin 16)))
    {π97 π19 π43 : Equiv.Perm (Fin 16)}
    (h97_mem : π97 ∈ H) (h19_mem : π19 ∈ H) (h43_mem : π43 ∈ H)
    -- `π97` is transitive (single 16-cycle)
    (h97_tr : ∀ i j : Fin 16, ∃ m < 16, (π97 ^ m) i = j)
    -- `π19` fixes one point and is transitive on the other 15
    {part19 : Fin 16 → Fin 2}
    (h19_inv : ∀ i, part19 (π19 i) = part19 i)
    (h19_c0 : (Finset.univ.filter (fun i => part19 i = 0)).card = 1)
    (h19_fix : ∀ i, part19 i = 0 → π19 i = i)
    (h19_tr : ∀ i j, part19 i = 1 → part19 j = 1 → ∃ m < 15, (π19 ^ m) i = j)
    -- `π43` has orbits of sizes 1, 2, 13
    {part43 : Fin 16 → Fin 3}
    (h43_c1 : (Finset.univ.filter (fun i => part43 i = 1)).card = 2)
    (h43_p0 : ∀ i, part43 i = 0 → π43 i = i)
    (h43_p1_pow : ∀ i, part43 i = 1 → (π43 ^ 2) i = i)
    (h43_p1_tr : ∀ i j, part43 i = 1 → part43 j = 1 → ∃ m < 2, (π43 ^ m) i = j)
    (h43_p2_pow : ∀ i, part43 i = 2 → (π43 ^ 13) i = i) :
    H = ⊤ := by
  -- 1. Extract the unique fixed point `i0` of `π19`
  obtain ⟨i0, hi0_set⟩ := Finset.card_eq_one.mp h19_c0
  have hi0 : part19 i0 = 0 := by
    have : i0 ∈ Finset.univ.filter (fun i => part19 i = 0) := by rw [hi0_set]; simp
    exact (Finset.mem_filter.mp this).2
  have hne_i0 : ∀ i : Fin 16, i ≠ i0 → part19 i = 1 := by
    intro i hne
    have h01 : part19 i = 0 ∨ part19 i = 1 := by
      have : (part19 i).val < 2 := (part19 i).isLt
      omega
    rcases h01 with h | h
    · exfalso
      have : i ∈ Finset.univ.filter (fun j => part19 j = 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hi0_set, Finset.mem_singleton] at this
      exact hne this
    · exact h
  -- 2. Prove 2-transitivity of `H`
  have htr : ∀ x y : Fin 16, ∃ g ∈ H, g x = y := by
    intro x y
    obtain ⟨m, -, hm⟩ := h97_tr x y
    exact ⟨π97 ^ m, H.pow_mem h97_mem m, hm⟩
  have h2tr : ∀ x₁ x₂ y₁ y₂ : Fin 16, x₁ ≠ x₂ → y₁ ≠ y₂ → ∃ g ∈ H, g x₁ = y₁ ∧ g x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ hx hy
    obtain ⟨g₁, hg₁, hgx⟩ := htr x₁ i0
    obtain ⟨g₂, hg₂, hgy⟩ := htr y₁ i0
    have hx' : g₁ x₂ ≠ i0 := fun h => hx (g₁.injective (hgx.trans h.symm))
    have hy' : g₂ y₂ ≠ i0 := fun h => hy (g₂.injective (hgy.trans h.symm))
    obtain ⟨m, -, hm⟩ := h19_tr (g₁ x₂) (g₂ y₂) (hne_i0 _ hx') (hne_i0 _ hy')
    have hfix_m : ∀ k : ℕ, (π19 ^ k) i0 = i0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h19_fix i0 hi0]
    refine ⟨g₂⁻¹ * π19 ^ m * g₁, H.mul_mem (H.mul_mem (H.inv_mem hg₂) (H.pow_mem h19_mem m)) hg₁, ?_, ?_⟩
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [hgx, hfix_m m, ← hgy, g₂.symm_apply_apply]
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [hm, g₂.symm_apply_apply]
  -- 3. Prove `π43 ^ 13` is a transposition `Equiv.swap a b`!
  obtain ⟨a, b, hab, hab_set⟩ := Finset.card_eq_two.mp h43_c1
  have ha : part43 a = 1 := by
    have : a ∈ Finset.univ.filter (fun i => part43 i = 1) := by rw [hab_set]; simp
    exact (Finset.mem_filter.mp this).2
  have hb : part43 b = 1 := by
    have : b ∈ Finset.univ.filter (fun i => part43 i = 1) := by rw [hab_set]; simp
    exact (Finset.mem_filter.mp this).2
  have h43_ab : π43 a = b := by
    obtain ⟨m, hm, hma⟩ := h43_p1_tr a b ha hb
    interval_cases m
    · simp at hma; exact (hab hma).elim
    · simpa using hma
  have h43_ba : π43 b = a := by
    have h2 := h43_p1_pow a ha
    rw [pow_two, Equiv.Perm.mul_apply, h43_ab] at h2
    exact h2
  have h43_13_eq : π43 ^ 13 = Equiv.swap a b := by
    apply Equiv.Perm.ext
    intro z
    have h012 : part43 z = 0 ∨ part43 z = 1 ∨ part43 z = 2 := by
      have := (part43 z).isLt
      omega
    rcases h012 with hz | hz | hz
    · -- orbit of size 1: `π43 z = z`
      have hfix : ∀ m : ℕ, (π43 ^ m) z = z := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h43_p0 z hz]
      have hza : z ≠ a := fun h => by rw [h, ha] at hz; simp at hz
      have hzb : z ≠ b := fun h => by rw [h, hb] at hz; simp at hz
      rw [hfix 13, Equiv.swap_apply_of_ne_of_ne hza hzb]
    · -- orbit of size 2: `{a, b}`
      have hmem : z ∈ ({a, b} : Finset (Fin 16)) := by
        rw [← hab_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
      have hpow2 : ∀ k : ℕ, (π43 ^ (2 * k)) z = z := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, h43_p1_pow z hz, ih]
      have h13 : (π43 ^ 13) z = π43 z := by
        have : (13 : ℕ) = 1 + 2 * 6 := by decide
        rw [this, pow_add, Equiv.Perm.mul_apply, hpow2 6, pow_one]
      rw [h13]
      rcases Finset.mem_insert.mp hmem with rfl | hzb
      · rw [h43_ab, Equiv.swap_apply_left]
      · rw [Finset.mem_singleton.mp hzb, h43_ba, Equiv.swap_apply_right]
    · -- orbit of size 13: `(π43 ^ 13) z = z`
      have hza : z ≠ a := fun h => by rw [h, ha] at hz; simp at hz
      have hzb : z ≠ b := fun h => by rw [h, hb] at hz; simp at hz
      rw [h43_p2_pow z hz, Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hswap : Equiv.swap a b ∈ H := h43_13_eq ▸ H.pow_mem h43_mem 13
  have _ := h19_inv
  exact perm_subgroup_eq_top_of_two_transitive_and_swap H h2tr hab hswap

end RealIPT2.Galois
