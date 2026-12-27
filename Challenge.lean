module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Constrained Shuffle Reduction for Finite Stars

Challenge interface for the UNARY-3-PARTITION reduction to constrained shuffle `CSh[F*]`
and its emitted-size bound (Zenodo DOI 10.5281/zenodo.25021105).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace FiniteStarShuffle

open scoped BigOperators

variable {α ι : Type*}

def copies (w : List α) (n : ℕ) : List α := (List.replicate n w).flatten

def Star (F : Finset (List α)) (w : List α) : Prop :=
  ∃ ws : List (List α), (∀ u ∈ ws, u ∈ F) ∧ ws.flatten = w

def score (weight : α → ℤ) (w : List α) : ℤ := (w.map weight).sum

section Trace
variable [DecidableEq ι]

def row (j : ι) (t : List (ι × α)) : List α :=
  t.filterMap (fun x => if x.1 = j then some x.2 else none)

def output (t : List (ι × α)) : List α := t.map Prod.snd

def CSh (F : Finset (List α)) (words : ι → List α) : Prop :=
  ∃ t : List (ι × α), (∀ j, row j t = words j) ∧ Star F (output t)

end Trace

section Words
variable [DecidableEq α]

def aPart (a : α) (w : List α) : List α := w.filter (· == a)
def other (a : α) (w : List α) : List α := w.filter (· != a)

def weight (a : α) (P Q : ℕ) (b : α) : ℤ := if b = a then Q else -(P : ℤ)

def firstHalf (a : α) (u : List α) (n : ℕ) : List α := copies (other a u) n
def secondHalf (a : α) (u : List α) (n : ℕ) : List α := copies (aPart a u) n

def filler (a : α) (u : List α) (S m T : ℕ) : List α :=
  copies (firstHalf a u (S*T) ++ secondHalf a u (S*T)) m

def job (a : α) (u : List α) (S x : ℕ) : List α :=
  secondHalf a u (S*x) ++ firstHalf a u (S*x)

def instanceWords (a : α) (u : List α) (S m T : ℕ) (x : ι → ℕ) :
    Option ι → List α
  | none => filler a u S m T
  | some j => job a u S (x j)

end Words

section Soundness
variable [DecidableEq α]

def letterWeight (a : α) (u : List α) : α → ℤ :=
  weight a (aPart a u).length (other a u).length

end Soundness

section Exact
variable [DecidableEq α]

def Admissible (F : Finset (List α)) (a : α) : Prop :=
  (∃ u ∈ F, a ∈ u) ∧ ∀ n : ℕ, 0 < n → List.replicate n a ∉ F

def prefixBound (F : Finset (List α)) (W : α → ℤ) : ℕ :=
  (F.filter fun u => score W u = 0).sup fun u =>
    (Finset.range (u.length + 1)).sup fun n => (score W (u.take n)).natAbs

def scaleFor (n M d : ℕ) : ℕ := ((n + 2)*M + d - 1)/d + 1

variable [Fintype ι]

def ThreePartition (x : ι → ℕ) (m T : ℕ) : Prop :=
  ∃ bin : ι → Fin m, ∀ k, let jobs := Finset.univ.filter (fun j => bin j = k)
    jobs.card = 3 ∧ ∑ j ∈ jobs, x j = T

end Exact

end FiniteStarShuffle

open FiniteStarShuffle
open scoped BigOperators

set_option warn.sorry false

/-- For every admissible finite language `F` and occurring letter `a` with no nonempty pure-`a`
word in `F`, one extremal generator `u ∈ F` gives a reduction from every valid unary 3-PARTITION
instance to `CSh[F*]`. -/
theorem amarilli_paperman_finite_star_three_partition {α : Type*} [DecidableEq α]
    (F : Finset (List α)) (a : α) (ha : Admissible F a) :
    ∃ u ∈ F, 0 < (aPart a u).length ∧ 0 < (other a u).length ∧
      (∀ v ∈ F, score (letterWeight a u) v ≤ 0) ∧
      ∀ (n m T : ℕ) (x : Fin n → ℕ), 0 < T → n = 3*m →
        (∀ j, 0 < x j) → (∀ j, 2*x j < T) → (∀ j, T < 4*x j) → (∑ j, x j = m*T) →
        let M := prefixBound F (letterWeight a u)
        let d := (aPart a u).length * (other a u).length
        let S := scaleFor n M d
        ThreePartition x m T ↔ CSh F (instanceWords a u S m T x) := by sorry

/-- Exact total length of all words emitted by the reduction gadget `instanceWords`. -/
theorem amarilli_paperman_emitted_size {α ι : Type*} [DecidableEq α] [Fintype ι]
    (a : α) (u : List α) (S m T : ℕ) (x : ι → ℕ)
    (htotal : ∑ j, x j = m*T) :
    (∑ j, (instanceWords a u S m T x j).length) =
      2 * ((aPart a u).length + (other a u).length) * S * m * T := by sorry
