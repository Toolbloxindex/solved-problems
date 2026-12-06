import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Defs

namespace Heilbronn

abbrev Point (R : Type) := R × R

def InSquare (p : Point ℝ) : Prop :=
  (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1)

def det {R : Type} [Ring R] (p q r : Point R) : R :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

noncomputable def area (p q r : Point ℝ) : ℝ := |det p q r| / 2

noncomputable def threshold : ℝ := 1 / 27

def Strict {n : ℕ} (p : Fin n → Point ℝ) : Prop :=
  ∀ i j k, i < j → j < k → threshold < area (p i) (p j) (p k)

def Achievable (t : ℝ) : Prop :=
  ∃ p : Fin 11 → Point ℝ, Function.Injective p ∧ (∀ i, InSquare (p i)) ∧
    ∀ i j k, i < j → j < k → t ≤ area (p i) (p j) (p k)

end Heilbronn
