module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Borel-Weil-Bott Weights and Hilbert Polynomial of the Veronese Ulrich Bundle

This module formalizes Section 2 of the paper (`sec:matrix`, following Eisenbud-Schreyer-Weyman):
for `m = n - 1 ≥ 1` and `d ≥ 2`, the partition `α_i = (m - 1 - i)(d - 1)` (`0 ≤ i < m`),
self-complementarity in the `m × α_0` rectangle, the shifted Borel-Weil-Bott weight vector
`w(t) = (t + m d, (m - 1) d, ..., d, 0)`, acyclicity (repeated entries) for `t = -j d`
(`1 ≤ j ≤ m`), exact inversion counts `0` at `t = 0` and `m` at `t = -(m + 1) d`, the Weyl
dimension formula `r = d ^ (m.choose 2)` for `S_α Q`, and the Hilbert polynomial
`χ(t) = (r / m!) ∏_{j=1}^m (t + j d)` with exact evaluations `χ(0) = (-1)^m χ(-(m + 1) d) = r d^m`.
-/

@[expose] public section

namespace Galuppi

/-- The ESW Veronese Ulrich partition `α = (α_0, ..., α_{m-1})` of length `m`,
indexed from `0`: `α_i = (m - 1 - i)(d - 1)`. -/
def ulrichPartition (m d : ℕ) (i : Fin m) : ℕ :=
  (m - 1 - i.1) * (d - 1)

/-- The partition `α` is weakly decreasing (strictly decreasing when `d ≥ 2`). -/
theorem ulrichPartition_antitone (m d : ℕ) :
    Antitone (ulrichPartition m d) := by
  intro i j hij
  unfold ulrichPartition
  exact Nat.mul_le_mul_right (d - 1) (Nat.sub_le_sub_left hij (m - 1))

/-- Self-complementarity in the `m × α_0` rectangle:
`α_i + α_{m - 1 - i} = (m - 1)(d - 1)`. -/
theorem ulrichPartition_self_complement (m d : ℕ) (i : Fin m) :
    ulrichPartition m d i + ulrichPartition m d ⟨m - 1 - i.1, by omega⟩ =
      (m - 1) * (d - 1) := by
  unfold ulrichPartition
  have h1 : m - 1 - (m - 1 - i.1) = i.1 := by omega
  rw [h1, ← Nat.add_mul]
  congr 1
  omega

/-- The top entry plus `d - 1` equals `m(d - 1)` when `m ≥ 1`. -/
theorem ulrichPartition_head_add (m d : ℕ) (hm : 1 ≤ m) :
    ulrichPartition m d ⟨0, hm⟩ + (d - 1) = m * (d - 1) := by
  unfold ulrichPartition
  simp only [Nat.sub_zero]
  have h : m - 1 + 1 = m := by omega
  calc (m - 1) * (d - 1) + (d - 1)
      = (m - 1 + 1) * (d - 1) := by ring
    _ = m * (d - 1) := by rw [h]

/-- The Weyl vector `ρ = (m, m - 1, ..., 1, 0)` of length `m + 1`. -/
def weylRho (m : ℕ) (k : Fin (m + 1)) : ℤ :=
  ((m - k.1 : ℕ) : ℤ)

/-- Highest weight of `F(t) ≅ S_α Q^∨(t + m(d - 1))` as a vector of length `m + 1`:
`(t + m(d - 1), α_0, ..., α_{m-1})`. -/
def ulrichHighestWeight (m d : ℕ) (t : ℤ) (k : Fin (m + 1)) : ℤ :=
  match k with
  | ⟨0, _⟩ => t + (m : ℤ) * ((d - 1 : ℕ) : ℤ)
  | ⟨j + 1, hj⟩ => (ulrichPartition m d ⟨j, Nat.lt_of_succ_lt_succ hj⟩ : ℤ)

/-- Shifted Borel-Weil-Bott weight vector `λ + ρ` for `F(t)`. -/
def bottWeight (m d : ℕ) (t : ℤ) (k : Fin (m + 1)) : ℤ :=
  ulrichHighestWeight m d t k + weylRho m k

/-- Explicit formula: `w(t)_0 = t + m d` and `w(t)_{j+1} = (m - 1 - j) d`. -/
theorem bottWeight_zero (m d : ℕ) (hd : 1 ≤ d) (t : ℤ) :
    bottWeight m d t ⟨0, Nat.succ_pos m⟩ = t + (m : ℤ) * (d : ℤ) := by
  unfold bottWeight ulrichHighestWeight weylRho
  have hd' : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  simp only [Nat.sub_zero, hd']
  ring

theorem bottWeight_succ (m d : ℕ) (hd : 1 ≤ d) (t : ℤ) (j : Fin m) :
    bottWeight m d t ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ =
      ((m - 1 - j.1 : ℕ) : ℤ) * (d : ℤ) := by
  unfold bottWeight ulrichHighestWeight weylRho ulrichPartition
  have hsub : m - (j.1 + 1) = m - 1 - j.1 := by omega
  have hd' : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
  rw [hsub]
  push_cast
  rw [hd']
  ring

/-- Acyclicity criterion in Borel-Weil-Bott: for every `1 ≤ j ≤ m`, the shifted weight vector
at `t = -j d` has a repeated entry (`w_0 = w_j`). -/
theorem bottWeight_repeated_of_mid (m d : ℕ) (hd : 1 ≤ d) (j : ℕ)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    bottWeight m d (-(j : ℤ) * (d : ℤ)) ⟨0, Nat.succ_pos m⟩ =
      bottWeight m d (-(j : ℤ) * (d : ℤ)) ⟨j, by omega⟩ := by
  rw [bottWeight_zero m d hd]
  have hlt : j - 1 < m := by omega
  have hj_eq : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨(j - 1) + 1, Nat.succ_lt_succ hlt⟩ := by
    apply Fin.ext; simp; omega
  rw [hj_eq, bottWeight_succ m d hd _ ⟨j - 1, hlt⟩]
  have hsub : ((m - 1 - (j - 1) : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := by omega
  rw [hsub]
  ring

/-- Number of inversions `(a, b)` with `a < b` and `v a < v b` (sorting length to reach
strictly decreasing order). -/
def inversionCount {k : ℕ} (v : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ v p.1 < v p.2).card

/-- At `t = 0` (`F` itself), the shifted weight vector is strictly decreasing,
so its inversion count is `0` (only `H^0` can be nonzero). -/
theorem bottWeight_zero_strictAnti (m d : ℕ) (hd : 1 ≤ d) :
    StrictAnti (bottWeight m d 0) := by
  intro a b hab
  cases a with
  | mk ai hai =>
    cases b with
    | mk bi hbi =>
      have hlt : ai < bi := hab
      cases bi with
      | zero => omega
      | succ bi' =>
        have hbi' : bi' < m := Nat.lt_of_succ_lt_succ hbi
        rw [bottWeight_succ m d hd 0 ⟨bi', hbi'⟩]
        cases ai with
        | zero =>
          rw [bottWeight_zero m d hd 0]
          have hle : m - 1 - bi' < m := by omega
          have hltZ : ((m - 1 - bi' : ℕ) : ℤ) < (m : ℤ) := by exact_mod_cast hle
          have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
          nlinarith
        | succ ai' =>
          have hai' : ai' < m := Nat.lt_of_succ_lt_succ hai
          rw [bottWeight_succ m d hd 0 ⟨ai', hai'⟩]
          have hltNat : m - 1 - bi' < m - 1 - ai' := by omega
          have hltZ : ((m - 1 - bi' : ℕ) : ℤ) < ((m - 1 - ai' : ℕ) : ℤ) := by exact_mod_cast hltNat
          have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
          nlinarith

theorem bottWeight_zero_inversionCount (m d : ℕ) (hd : 1 ≤ d) :
    inversionCount (bottWeight m d 0) = 0 := by
  unfold inversionCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  have hanti := bottWeight_zero_strictAnti m d hd h.1
  omega

/-- At `t = -(m + 1) d` (`F(-n d)`), the shifted weight vector has distinct entries and
exact inversion count `m` (the first entry `-d` passes all `m` remaining entries, so
only `H^m` can be nonzero). -/
theorem bottWeight_top_injective (m d : ℕ) (hd : 1 ≤ d) :
    Function.Injective (bottWeight m d (-((m + 1 : ℕ) : ℤ) * (d : ℤ))) := by
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  intro a b hab
  cases a with
  | mk ai hai =>
    cases b with
    | mk bi hbi =>
      apply Fin.ext
      simp only
      cases ai with
      | zero =>
        cases bi with
        | zero => rfl
        | succ bi' =>
          rw [bottWeight_zero m d hd, bottWeight_succ m d hd _ ⟨bi', Nat.lt_of_succ_lt_succ hbi⟩] at hab
          have hnonneg : (0 : ℤ) ≤ ((m - 1 - bi' : ℕ) : ℤ) * (d : ℤ) := by positivity
          have hneg : -((m + 1 : ℕ) : ℤ) * (d : ℤ) + (m : ℤ) * (d : ℤ) = -(d : ℤ) := by
            push_cast; ring
          linarith
      | succ ai' =>
        cases bi with
        | zero =>
          rw [bottWeight_zero m d hd, bottWeight_succ m d hd _ ⟨ai', Nat.lt_of_succ_lt_succ hai⟩] at hab
          have hnonneg : (0 : ℤ) ≤ ((m - 1 - ai' : ℕ) : ℤ) * (d : ℤ) := by positivity
          have hneg : -((m + 1 : ℕ) : ℤ) * (d : ℤ) + (m : ℤ) * (d : ℤ) = -(d : ℤ) := by
            push_cast; ring
          linarith
        | succ bi' =>
          rw [bottWeight_succ m d hd _ ⟨ai', Nat.lt_of_succ_lt_succ hai⟩,
              bottWeight_succ m d hd _ ⟨bi', Nat.lt_of_succ_lt_succ hbi⟩] at hab
          have heq : ((m - 1 - ai' : ℕ) : ℤ) = ((m - 1 - bi' : ℕ) : ℤ) :=
            mul_right_cancel₀ (ne_of_gt hdpos) hab
          have heqN : m - 1 - ai' = m - 1 - bi' := by exact_mod_cast heq
          omega

theorem bottWeight_top_inversionCount (m d : ℕ) (hd : 1 ≤ d) :
    inversionCount (bottWeight m d (-((m + 1 : ℕ) : ℤ) * (d : ℤ))) = m := by
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  unfold inversionCount
  have hS : (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) =>
      p.1 < p.2 ∧
        bottWeight m d (-((m + 1 : ℕ) : ℤ) * (d : ℤ)) p.1 <
        bottWeight m d (-((m + 1 : ℕ) : ℤ) * (d : ℤ)) p.2) =
      Finset.univ.image (fun j : Fin m => (⟨0, Nat.succ_pos m⟩, ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hw⟩
      cases a with
      | mk ai hai =>
        cases b with
        | mk bi hbi =>
          cases bi with
          | zero => exact absurd hlt (by simp)
          | succ bi' =>
            have hbi' : bi' < m := Nat.lt_of_succ_lt_succ hbi
            cases ai with
            | zero =>
              exact ⟨⟨bi', hbi'⟩, rfl⟩
            | succ ai' =>
              have hai' : ai' < m := Nat.lt_of_succ_lt_succ hai
              rw [bottWeight_succ m d hd _ ⟨ai', hai'⟩,
                  bottWeight_succ m d hd _ ⟨bi', hbi'⟩] at hw
              have hltN : ai' < bi' := by
                have : ai' + 1 < bi' + 1 := hlt
                omega
              have hleN : m - 1 - bi' ≤ m - 1 - ai' := by omega
              have hleZ : ((m - 1 - bi' : ℕ) : ℤ) ≤ ((m - 1 - ai' : ℕ) : ℤ) := by exact_mod_cast hleN
              nlinarith
    · rintro ⟨j, hjb⟩
      rcases Prod.mk.inj hjb with ⟨rfl, rfl⟩
      refine ⟨by simp [Fin.lt_def], ?_⟩
      rw [bottWeight_zero m d hd, bottWeight_succ m d hd _ j]
      have hneg : -((m + 1 : ℕ) : ℤ) * (d : ℤ) + (m : ℤ) * (d : ℤ) = -(d : ℤ) := by
        push_cast; ring
      have hnonneg : (0 : ℤ) ≤ ((m - 1 - j.1 : ℕ) : ℤ) * (d : ℤ) := by positivity
      linarith
  rw [hS, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have := congr_arg (fun p : Fin (m + 1) × Fin (m + 1) => p.2.1) h
    dsimp only at this
    apply Fin.ext
    omega

/-- The set of strictly ordered pairs `(i, j)` in `Fin m × Fin m`. -/
def strictPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2

/-- The cardinality of `strictPairs m` is `m.choose 2`. -/
theorem card_strictPairs (m : ℕ) : (strictPairs m).card = m.choose 2 := by
  induction m with
  | zero => simp [strictPairs]
  | succ m ih =>
    have hsplit : strictPairs (m + 1) =
        (strictPairs m).image (fun p => (p.1.castSucc, p.2.castSucc)) ∪
        Finset.univ.image (fun i : Fin m => (i.castSucc, Fin.last m)) := by
      ext ⟨a, b⟩
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_image]
      constructor
      · intro hab
        by_cases hb : b = Fin.last m
        · subst hb
          right
          have ha : a.1 < m := hab
          exact ⟨⟨a.1, ha⟩, rfl⟩
        · left
          have hb' : b.1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.2) (fun h => hb (Fin.ext h))
          have ha' : a.1 < m := lt_trans hab hb'
          exact ⟨(⟨a.1, ha'⟩, ⟨b.1, hb'⟩), hab, rfl⟩
      · rintro (⟨p, hp, h⟩ | ⟨i, h⟩)
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact hp
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact i.2
    have hdisj : Disjoint
        ((strictPairs m).image (fun p => (p.1.castSucc, p.2.castSucc)))
        (Finset.univ.image (fun i : Fin m => (i.castSucc, Fin.last m))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i, _, hi⟩
      have h2 := congr_arg (fun q : Fin (m + 1) × Fin (m + 1) => q.2.1) hi
      simp only [Fin.val_last, Fin.val_castSucc] at h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun p q h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.castSucc_injective m h1) (Fin.castSucc_injective m h2)),
      Finset.card_image_of_injective _ (fun i j h =>
        Fin.castSucc_injective m (Prod.mk.inj h).1),
      ih, Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- Weyl dimension formula for the Schur functor `S_α(ℂ^m)`:
`∏_{0 ≤ i < j < m} ((α_i - α_j) + (j - i)) / (j - i) = d ^ (m.choose 2)`. -/
def weylRank (m d : ℕ) : ℚ :=
  ∏ p ∈ strictPairs m,
    (((ulrichPartition m d p.1 : ℚ) - (ulrichPartition m d p.2 : ℚ)) +
      ((p.2.1 : ℚ) - (p.1.1 : ℚ))) / ((p.2.1 : ℚ) - (p.1.1 : ℚ))

theorem weylRank_eq_pow (m d : ℕ) (hd : 1 ≤ d) :
    weylRank m d = (d : ℚ) ^ (m.choose 2) := by
  unfold weylRank
  have hterm : ∀ p ∈ strictPairs m,
      (((ulrichPartition m d p.1 : ℚ) - (ulrichPartition m d p.2 : ℚ)) +
        ((p.2.1 : ℚ) - (p.1.1 : ℚ))) / ((p.2.1 : ℚ) - (p.1.1 : ℚ)) = (d : ℚ) := by
    intro p hp
    have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
    have hne : ((p.2.1 : ℚ) - (p.1.1 : ℚ)) ≠ 0 := by
      have : (p.1.1 : ℚ) < (p.2.1 : ℚ) := by exact_mod_cast hlt
      linarith
    have h1 : ((m - 1 - p.1.1 : ℕ) : ℚ) = (m : ℚ) - 1 - (p.1.1 : ℚ) := by
      have : p.1.1 ≤ m - 1 := by omega
      have h1m : 1 ≤ m := by omega
      rw [Nat.cast_sub this, Nat.cast_sub h1m, Nat.cast_one]
    have h2 : ((m - 1 - p.2.1 : ℕ) : ℚ) = (m : ℚ) - 1 - (p.2.1 : ℚ) := by
      have : p.2.1 ≤ m - 1 := by omega
      have h1m : 1 ≤ m := by omega
      rw [Nat.cast_sub this, Nat.cast_sub h1m, Nat.cast_one]
    have hdq : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
    unfold ulrichPartition
    push_cast
    rw [h1, h2, hdq]
    field_simp [hne]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_strictPairs]

/-- The Hilbert polynomial `χ(P, F(t)) = (r / m!) ∏_{j=1}^m (t + j d)` in `ℚ[t]`,
with `r = d ^ (m.choose 2)`. -/
noncomputable def ulrichHilbertPoly (m d : ℕ) : Polynomial ℚ :=
  Polynomial.C (((d : ℚ) ^ (m.choose 2)) / (m.factorial : ℚ)) *
    ∏ j ∈ Finset.Icc 1 m, (Polynomial.X + Polynomial.C ((j : ℚ) * (d : ℚ)))

/-- Roots of `χ(P, F(t))`: vanishes at `t = -j d` for every `1 ≤ j ≤ m`. -/
theorem ulrichHilbertPoly_eval_neg_mul (m d j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    (ulrichHilbertPoly m d).eval (-(j : ℚ) * (d : ℚ)) = 0 := by
  unfold ulrichHilbertPoly
  rw [Polynomial.eval_mul, ← Polynomial.coe_evalRingHom, map_prod]
  have hmem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
  have hzero : Polynomial.evalRingHom (-(j : ℚ) * (d : ℚ))
      (Polynomial.X + Polynomial.C ((j : ℚ) * (d : ℚ))) = 0 := by
    simp
  rw [Finset.prod_eq_zero hmem hzero, mul_zero]

/-- Product of `1, ..., m` over `ℚ` equals `m!`. -/
private theorem prod_Icc_cast_eq_factorial (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, (j : ℚ)) = (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by
      simp
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    push_cast
    ring

/-- Evaluation at `t = 0`: `χ(P, F(0)) = r * d^m` (`h^0(P, F) = r d^m`). -/
theorem ulrichHilbertPoly_eval_zero (m d : ℕ) :
    (ulrichHilbertPoly m d).eval 0 = (d : ℚ) ^ (m.choose 2) * (d : ℚ) ^ m := by
  unfold ulrichHilbertPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_prod]
  have hprod : (∏ j ∈ Finset.Icc 1 m,
      Polynomial.evalRingHom (0 : ℚ) (Polynomial.X + Polynomial.C ((j : ℚ) * (d : ℚ)))) =
      (m.factorial : ℚ) * (d : ℚ) ^ m := by
    have h1 : ∀ j ∈ Finset.Icc 1 m,
        Polynomial.evalRingHom (0 : ℚ) (Polynomial.X + Polynomial.C ((j : ℚ) * (d : ℚ))) =
          (j : ℚ) * (d : ℚ) := by
      intro j _; simp
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
      prod_Icc_cast_eq_factorial, Finset.prod_const, Nat.card_Icc]
    simp
  rw [hprod]
  have hfac : (m.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hfac]

/-- Evaluation at `t = -(m + 1) d`: `(-1)^m χ(P, F(-(m + 1) d)) = r * d^m`
(`h^m(P, F(-n d)) = r d^m`). -/
theorem ulrichHilbertPoly_eval_top (m d : ℕ) :
    (-1 : ℚ) ^ m * (ulrichHilbertPoly m d).eval (-((m + 1 : ℕ) : ℚ) * (d : ℚ)) =
      (d : ℚ) ^ (m.choose 2) * (d : ℚ) ^ m := by
  unfold ulrichHilbertPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_prod]
  have hprod : (∏ j ∈ Finset.Icc 1 m,
      Polynomial.evalRingHom (-((m + 1 : ℕ) : ℚ) * (d : ℚ))
        (Polynomial.X + Polynomial.C ((j : ℚ) * (d : ℚ)))) =
      (-1 : ℚ) ^ m * (m.factorial : ℚ) * (d : ℚ) ^ m := by
    have h1 : ∀ j ∈ Finset.Icc 1 m,
        Polynomial.evalRingHom (-((m + 1 : ℕ) : ℚ) * (d : ℚ))
          (Polynomial.X + Polynomial.C ((j : ℚ) * (d : ℚ))) =
          (-1 : ℚ) * (((m + 1 - j : ℕ) : ℚ) * (d : ℚ)) := by
      intro j hj
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hjle : j ≤ m + 1 := by omega
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      rw [Nat.cast_sub hjle]
      push_cast
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, Finset.prod_mul_distrib, Finset.prod_const]
    -- Reindex `j ↦ m + 1 - j` on `Icc 1 m`
    have hbij : (∏ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℚ)) =
        ∏ k ∈ Finset.Icc 1 m, (k : ℚ) := by
      refine Finset.prod_bij (fun j _ => m + 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        rcases Finset.mem_Icc.mp hj₁ with ⟨_, h1b⟩
        rcases Finset.mem_Icc.mp hj₂ with ⟨_, h2b⟩
        omega
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
        refine ⟨m + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij, prod_Icc_cast_eq_factorial, Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hprod]
  have hfac : (m.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  have hsign : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  calc (-1 : ℚ) ^ m * ((d : ℚ) ^ m.choose 2 / (m.factorial : ℚ) *
          ((-1 : ℚ) ^ m * (m.factorial : ℚ) * (d : ℚ) ^ m))
      = ((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) *
          ((d : ℚ) ^ m.choose 2 / (m.factorial : ℚ) * (m.factorial : ℚ) * (d : ℚ) ^ m) := by ring
    _ = 1 * ((d : ℚ) ^ m.choose 2 * (d : ℚ) ^ m) := by
        rw [hsign, div_mul_cancel₀ _ hfac]
    _ = (d : ℚ) ^ m.choose 2 * (d : ℚ) ^ m := one_mul _

end Galuppi
