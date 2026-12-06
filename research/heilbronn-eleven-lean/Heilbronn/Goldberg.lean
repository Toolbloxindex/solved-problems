import Heilbronn.Geometry
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Heilbronn
set_option maxRecDepth 8192

/-- Goldberg (1972), as transcribed in §3 of Correia v3.0, in units of 1/18. -/
def goldbergInt : Fin 11 → Point ℤ :=
  ![(6, 0), (12, 0), (0, 4), (18, 4), (6, 8), (12, 8),
    (0, 12), (18, 12), (9, 14), (3, 18), (15, 18)]

noncomputable def goldberg (i : Fin 11) : Point ℝ :=
  ((goldbergInt i).1 / 18, (goldbergInt i).2 / 18)

def goldbergDet (i j k : Fin 11) : ℤ :=
  det (goldbergInt i) (goldbergInt j) (goldbergInt k)

def goldbergTriples : List (Fin 11 × Fin 11 × Fin 11) :=
  (List.finRange 11).flatMap fun i =>
    (List.finRange 11).flatMap fun j =>
      ((List.finRange 11).filter fun k => decide (i < j ∧ j < k)).map fun k =>
        (i, j, k)

theorem goldberg_triangle_count : goldbergTriples.length = 165 := by decide

theorem goldberg_contact_count :
    (goldbergTriples.filter fun (i, j, k) => decide (|goldbergDet i j k| = 24)).length
      = 28 := by decide

theorem goldberg_integer_minimum :
    goldbergTriples.all (fun (i, j, k) => decide (24 ≤ |goldbergDet i j k|)) = true := by
  decide

private theorem ordered_mem_goldbergTriples (i j k : Fin 11) (hij : i < j) (hjk : j < k) :
    (i, j, k) ∈ goldbergTriples := by
  simp [goldbergTriples, hij, hjk]

private theorem goldberg_area (i j k : Fin 11) :
    area (goldberg i) (goldberg j) (goldberg k) = (|goldbergDet i j k| : ℤ) / (648 : ℝ) := by
  have h : det (goldberg i) (goldberg j) (goldberg k) = (goldbergDet i j k : ℝ) / 324 := by
    push_cast [goldberg, goldbergDet, det]
    ring
  rw [area, h, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 324), ← Int.cast_abs]
  ring

private theorem goldberg_int_square :
    ∀ i : Fin 11, (0 ≤ (goldbergInt i).1 ∧ (goldbergInt i).1 ≤ 18) ∧
      (0 ≤ (goldbergInt i).2 ∧ (goldbergInt i).2 ≤ 18) := by decide

theorem goldberg_square (i : Fin 11) : InSquare (goldberg i) := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := goldberg_int_square i
  exact ⟨⟨div_nonneg (by exact_mod_cast hx0) (by norm_num),
      (div_le_iff₀ (by norm_num)).2 (by simpa using (Int.cast_le (R := ℝ)).2 hx1)⟩,
    div_nonneg (by exact_mod_cast hy0) (by norm_num),
    (div_le_iff₀ (by norm_num)).2 (by simpa using (Int.cast_le (R := ℝ)).2 hy1)⟩

private theorem goldberg_int_injective :
    ∀ i j : Fin 11, goldbergInt i = goldbergInt j → i = j := by decide

theorem goldberg_injective : Function.Injective goldberg := by
  intro i j h
  apply goldberg_int_injective i j
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change ((goldbergInt i).1 : ℝ) / 18 = ((goldbergInt j).1 : ℝ) / 18 at hx
    have hcast : ((goldbergInt i).1 : ℝ) = (goldbergInt j).1 := by linarith
    exact_mod_cast hcast
  · have hy := congrArg Prod.snd h
    change ((goldbergInt i).2 : ℝ) / 18 = ((goldbergInt j).2 : ℝ) / 18 at hy
    have hcast : ((goldbergInt i).2 : ℝ) = (goldbergInt j).2 := by linarith
    exact_mod_cast hcast

theorem goldberg_lower (i j k : Fin 11) (hij : i < j) (hjk : j < k) :
    threshold ≤ area (goldberg i) (goldberg j) (goldberg k) := by
  have h := List.all_eq_true.mp goldberg_integer_minimum (i, j, k)
    (ordered_mem_goldbergTriples i j k hij hjk)
  have hcast : (24 : ℝ) ≤ (|goldbergDet i j k| : ℤ) := by exact_mod_cast of_decide_eq_true h
  rw [goldberg_area, threshold]
  linarith

theorem goldberg_equality : area (goldberg 0) (goldberg 1) (goldberg 2) = threshold := by
  have h : |goldbergDet 0 1 2| = 24 := by decide
  rw [goldberg_area, h, threshold]
  norm_num

theorem goldberg_attains : Achievable threshold :=
  ⟨goldberg, goldberg_injective, goldberg_square, goldberg_lower⟩

#print axioms goldberg_integer_minimum
#print axioms goldberg_contact_count
#print axioms goldberg_equality
#print axioms goldberg_attains

end Heilbronn
