import Std

/-! The local common-neighbor obstruction for the pointwise order-275 action.
The graph-to-quotient reduction and the quotient enumeration are separate. -/
namespace Moore57.Stage9

def multiplier (i : Fin 4) : Fin 11 :=
  if i = 0 then 3 else if i = 1 then 4 else if i = 2 then 5 else 9

def inverseOneMinus (i : Fin 4) : Fin 11 :=
  if i = 0 then 5 else if i = 1 then 7 else if i = 2 then 8 else 4

def affineMap (a b : Fin 11) (i : Fin 4) (x : Fin 11) : Fin 11 :=
  b + multiplier i * (x - a)

def fixedCopy (a b : Fin 11) (i : Fin 4) : Fin 11 :=
  (b - multiplier i * a) * inverseOneMinus i

theorem affineFacts :
    ∀ a b : Fin 11, a ≠ b → ∀ i : Fin 4,
      affineMap a b i a = b ∧
      affineMap a b i (fixedCopy a b i) = fixedCopy a b i ∧
      fixedCopy a b i ≠ a ∧
      fixedCopy a b i ≠ b ∧
      (∀ j : Fin 4, i ≠ j → fixedCopy a b i ≠ fixedCopy a b j) := by
  decide

def Misses {V : Type} (adj : V → V → Prop) (copy : Fin 11 → V → Prop)
    (x : V) (c : Fin 11) : Prop :=
  ∀ w, copy c w → ¬ adj x w

/-- Each of the four automorphisms rules out neighbors of x in its fixed copy. -/
theorem fourForcedMisses {V : Type} {adj : V → V → Prop} {copy : Fin 11 → V → Prop}
    {x y z : V} {a b : Fin 11} (move : Fin 4 → V → V)
    (hab : a ≠ b)
    (unique : ∀ {p q s t}, p ≠ q → adj p s → adj q s → adj p t → adj q t → s = t)
    (xy : adj x y) (xz : adj x z)
    (preserves : ∀ i {p q}, adj p q → adj (move i p) (move i q))
    (movesX : ∀ i, x ≠ move i x)
    (movesY : ∀ i, move i y = z)
    (fixes : ∀ i w, copy (fixedCopy a b i) w → move i w = w)
    (zOutside : ∀ c, c ≠ b → ¬ copy c z) :
    ∀ i, Misses adj copy x (fixedCopy a b i) := by
  intro i w hw xw
  have moveXz : adj (move i x) z := by
    simpa only [movesY i] using preserves i xy
  have moveXw : adj (move i x) w := by
    simpa only [fixes i w hw] using preserves i xw
  have hwz := unique (movesX i) xw moveXw xz moveXz
  exact zOutside _ (affineFacts a b hab i).2.2.2.1 (hwz ▸ hw)

theorem mixedColumnTwo {s : Nat} (twoNeighbors : 2 ≤ s)
    (copyBound : 5 + s + 4 ≤ 11) : s = 2 := by
  have hitsBound : 5 + s ≤ 7 := Nat.le_of_add_le_add_right copyBound
  exact Nat.le_antisymm (Nat.le_of_add_le_add_left hitsBound) twoNeighbors

#print axioms affineFacts
#print axioms fourForcedMisses
#print axioms mixedColumnTwo
end Moore57.Stage9
