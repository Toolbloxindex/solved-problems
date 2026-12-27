module

/-!
# Canonical Chamberlin-Courant Tilings of Rectangular Single-Crossing Grids Are Laminar

Challenge interface for the structural laminarity theorem and optimality transfer
resolving Conjecture 1 / Conjecture 22 of Constantinescu and Elkind
(Zenodo DOI 10.5281/zenodo.25025676). Pure `Init`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

universe u

namespace SCG

structure Box where
  top : Nat
  bot : Nat
  left : Nat
  right : Nat

def Box.Has (B : Box) (i j : Nat) : Prop :=
  B.top ≤ i ∧ i ≤ B.bot ∧ B.left ≤ j ∧ j ≤ B.right

def Between (a b x : Nat) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

abbrev Profile (m : Nat) := Nat → Nat → Fin m → Nat
abbrev Assignment (m : Nat) := Nat → Nat → Fin m

def SingleCrossing {m : Nat} (B : Box) (p : Profile m) : Prop :=
  ∀ a b i j i' j' u v, B.Has i j → B.Has i' j' →
    Between i i' u → Between j j' v →
    p i j a < p i j b → p i' j' a < p i' j' b → p u v a < p u v b

def Strict {m : Nat} (B : Box) (p : Profile m) : Prop :=
  ∀ i j, B.Has i j → ∀ ⦃a b⦄, a ≠ b → p i j a < p i j b ∨ p i j b < p i j a

def Active {m : Nat} (B : Box) (w : Assignment m) (a : Fin m) : Prop :=
  ∃ i j, B.Has i j ∧ w i j = a

def Canonical {m : Nat} (B : Box) (p : Profile m) (w : Assignment m) : Prop :=
  ∀ i j, B.Has i j → ∀ a, Active B w a → w i j ≠ a → p i j (w i j) < p i j a

def RowCut {m : Nat} (B : Box) (w : Assignment m) (t : Nat) : Prop :=
  ∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j' → (i ≤ t ↔ i' ≤ t)

def ColCut {m : Nat} (B : Box) (w : Assignment m) (t : Nat) : Prop :=
  ∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j' → (j ≤ t ↔ j' ≤ t)

inductive Laminar {m : Nat} (w : Assignment m) : Box → Prop where
  | leaf {B} : (∀ i j i' j', B.Has i j → B.Has i' j' → w i j = w i' j') → Laminar w B
  | row {B t} : B.top ≤ t → t < B.bot → RowCut B w t →
      Laminar w { B with bot := t } → Laminar w { B with top := t + 1 } → Laminar w B
  | col {B t} : B.left ≤ t → t < B.right → ColCut B w t →
      Laminar w { B with right := t } → Laminar w { B with left := t + 1 } → Laminar w B

/-- A list of at most k candidates covers all representatives used on the grid. -/
def Feasible {m} (B : Box) (k : Nat) (w : Assignment m) : Prop :=
  ∃ committee : List (Fin m), committee.length ≤ k ∧
    ∀ i j, B.Has i j → w i j ∈ committee

end SCG

open SCG

set_option warn.sorry false

/-- Every canonical (best-in-committee) assignment on a finite rectangular single-crossing grid
with strict preferences admits a recursive laminar guillotine dissection. -/
theorem scg_canonical_laminar {m : Nat} (B : Box) (p : Profile m) (w : Assignment m)
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right)
    (sc : SingleCrossing B p) (strict : Strict B p) (can : Canonical B p w) :
    Laminar w B := by sorry

/-- Every feasible optimal assignment under any transitive cost monotone under pointwise rank
improvement can be replaced by a feasible laminar optimal assignment at the same budget `k`. -/
theorem scg_laminar_optimum {m : Nat} {Cost : Type u} (B : Box) (p : Profile m) (k : Nat)
    (w : Assignment m) (value : Assignment m → Cost) (leCost : Cost → Cost → Prop)
    (trans : ∀ ⦃x y z⦄, leCost x y → leCost y z → leCost x z)
    (monotone : ∀ x y, (∀ i j, B.Has i j → p i j (x i j) ≤ p i j (y i j)) →
      leCost (value x) (value y))
    (hr : B.top ≤ B.bot) (hc : B.left ≤ B.right) (sc : SingleCrossing B p)
    (strict : Strict B p) (feasible : Feasible B k w)
    (optimal : ∀ x, Feasible B k x → leCost (value w) (value x)) :
    ∃ z, Feasible B k z ∧ Laminar z B ∧ ∀ x, Feasible B k x → leCost (value z) (value x) := by sorry
