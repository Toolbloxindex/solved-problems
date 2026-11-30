/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import DiscoveryExponential

namespace RepeatedTableaux
open Finset PowerSeries

/-- Equation (2), on the cells of any finite subset of the integer lattice. -/
def cellPrecedes {D : Finset (ℤ × ℤ)} (u v : D) : Prop :=
  u.val.1 ≤ v.val.1 ∧ u.val.2 ≤ v.val.2

/-- Dal Zovo (4) and (5): every cell occurs, and comparable occurrences respect time. -/
def sourceFilling (D : Finset (ℤ × ℤ)) {n : ℕ} (w : Fin n → D) : Prop :=
  Function.Surjective w ∧ ∀ i j, i < j →
    (cellPrecedes (w i) (w j) ∨ (¬ cellPrecedes (w i) (w j) ∧ ¬ cellPrecedes (w j) (w i)))

noncomputable def diagramCount (D : Finset (ℤ × ℤ)) (n : ℕ) : ℕ := by
  classical exact Fintype.card {w : Fin n → D // sourceFilling D w}

theorem legal_univ_iff (D : Finset (ℤ × ℤ)) {n : ℕ} (w : Fin n → D) :
    Legal Finset.univ w ↔ sourceFilling D w := by
  classical
  simp only [Legal, Finset.coe_univ, Set.range_eq_univ, sourceFilling, Ordered]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun _ => ?_
  change (¬ w j < w i) ↔ (w i ≤ w j ∨ (¬ w i ≤ w j ∧ ¬ w j ≤ w i))
  rw [lt_iff_le_not_ge]
  tauto

theorem diagramCount_eq (D : Finset (ℤ × ℤ)) (n : ℕ) :
    diagramCount D n = count (Finset.univ : Finset D) n := by
  classical
  unfold diagramCount count
  rw [Fintype.card_subtype]
  simp only [legal_univ_iff, Finset.sum_boole, Nat.cast_id]

/-- The exponential series of equation (6) evaluated by a finite sum of exponential polynomials. -/
theorem dalZovo_fixed_diagram (D : Finset (ℤ × ℤ)) :
    (mk fun n => (diagramCount D n : ℚ) / n.factorial) =
      ∑ l ∈ extensions (Finset.univ : Finset D), (discoveryFormula l).series := by
  simp only [diagramCount_eq]
  exact exponentialSeries_first_discovery _

end RepeatedTableaux
#print axioms RepeatedTableaux.dalZovo_fixed_diagram
