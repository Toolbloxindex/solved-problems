import Heilbronn.Strips
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Heilbronn

inductive Family
  | f4 | f5 | f6
  deriving DecidableEq, Repr

def Family.count : Family → ℕ
  | .f4 => 4
  | .f5 => 5
  | .f6 => 6

abbrev Parameters := Fin 6 → ℝ
abbrev SupportBox := Fin 6 → Interval

def pointInterval (v : ℤ) : Interval := ⟨v, v⟩
def unitInterval : Interval := ⟨0, scale⟩
def unitSupportBox : SupportBox := fun _ => unitInterval

def InSupportBox (b : SupportBox) (u : Parameters) : Prop :=
  ∀ i, (b i).Contains (u i)

def intervalPlacement (f : Family) (b : SupportBox) (i : Fin 11) : Rectangle :=
  let z := pointInterval 0
  let o := pointInterval scale
  let s := unitInterval
  match f, i.val with
  | .f4, 0 => ⟨z, z⟩
  | .f4, 1 => ⟨o, z⟩
  | .f4, 2 => ⟨z, b 0⟩
  | .f4, 3 => ⟨b 1, o⟩
  | .f5, 0 => ⟨z, z⟩
  | .f5, 1 => ⟨z, b 0⟩
  | .f5, 2 => ⟨b 1, z⟩
  | .f5, 3 => ⟨o, b 2⟩
  | .f5, 4 => ⟨b 3, o⟩
  | .f6, 0 => ⟨z, b 0⟩
  | .f6, 1 => ⟨z, b 1⟩
  | .f6, 2 => ⟨b 2, z⟩
  | .f6, 3 => ⟨b 3, z⟩
  | .f6, 4 => ⟨o, b 4⟩
  | .f6, 5 => ⟨b 5, o⟩
  | _, _ => ⟨s, s⟩

/-- The order conditions in the F4, F5 and F6 table in §4.
Parameter order is (b,f), (b,d,e,f), or (a,b,c,d,e,f), respectively. -/
def SupportOrder (f : Family) (u : Parameters) : Prop :=
  match f with
  | .f4 => True
  | .f5 => u 2 ≤ u 0 ∧ u 3 ≤ u 1 ∧ u 1 ≤ u 0
  | .f6 => u 0 < u 1 ∧ u 2 < u 3 ∧ u 0 ≤ u 4 ∧ u 4 ≤ u 1 ∧
      u 2 ≤ u 5 ∧ u 5 ≤ u 3 ∧ u 0 + u 3 ≤ u 1 + u 2

/-- The normalized parametrization with its free points in the closed square. -/
def Normalized (f : Family) (u : Parameters) (p : Fin 11 → Point ℝ) : Prop :=
  (∀ i, InSquare (p i)) ∧ InSupportBox unitSupportBox u ∧ SupportOrder f u ∧
  match f with
  | .f4 => p 0 = (0, 0) ∧ p 1 = (1, 0) ∧ p 2 = (0, u 0) ∧ p 3 = (u 1, 1)
  | .f5 => p 0 = (0, 0) ∧ p 1 = (0, u 0) ∧ p 2 = (u 1, 0) ∧
      p 3 = (1, u 2) ∧ p 4 = (u 3, 1)
  | .f6 => p 0 = (0, u 0) ∧ p 1 = (0, u 1) ∧ p 2 = (u 2, 0) ∧
      p 3 = (u 3, 0) ∧ p 4 = (1, u 4) ∧ p 5 = (u 5, 1)

/-- The affine enclosure, contact and corner-case reductions in paper §4,
following Panorias v1.1 §§3.2–3.4. This is a hypothesis of the final implication. -/
def AffineBoundaryReduction : Prop :=
  ∀ p : Fin 11 → Point ℝ, (∀ i, InSquare (p i)) → Strict p →
    ∃ (f : Family) (u : Parameters) (q : Fin 11 → Point ℝ),
      Normalized f u q ∧ Strict q

theorem unitInterval_contains {v : ℝ} (h : 0 ≤ v ∧ v ≤ 1) :
    unitInterval.Contains v := by
  constructor <;> simp only [unitInterval]
  · exact_mod_cast mul_nonneg (by norm_num [scale] : (0 : ℝ) ≤ scale) h.1
  · have hm := mul_le_mul_of_nonneg_left h.2 (by norm_num [scale] : (0 : ℝ) ≤ scale)
    simpa using hm

theorem intervalPlacement_contains {f : Family} {u : Parameters} {b : SupportBox}
    {p : Fin 11 → Point ℝ} (hn : Normalized f u p) (hu : InSupportBox b u) (i : Fin 11) :
    (intervalPlacement f b i).Contains (p i) := by
  have sq := hn.1 i
  have hx := unitInterval_contains sq.1
  have hy := unitInterval_contains sq.2
  have fix₀ : (pointInterval 0).Contains 0 := by norm_num [pointInterval, Interval.Contains]
  have fix₁ : (pointInterval scale).Contains 1 := by norm_num [pointInterval, Interval.Contains]
  have h := hn.2.2.2
  cases f <;> fin_cases i <;>
    simp_all [Normalized, intervalPlacement, Rectangle.Contains] <;>
    exact hu _

end Heilbronn
