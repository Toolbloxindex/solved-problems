import Mathlib

/-!
# Uniform spatial norm lower bound for tuples in SU(2)

Source: https://mathoverflow.net/questions/93179 (Yemon Choi en a marre, 2012-04-05; CC BY-SA).
Credit: @Toolbloxindex

Does there exist $c\in (0,1]$ such that, for any $n$, there exist $g_1,\dots, g_n\in \SU(2)$ satisfying
 $$ \inf_{k\geq 1} \inf \left\{ 
{\left\Vert \sum_{i=1}^n a_i \otimes \lambda(g_i) \right\Vert}_{M_k\otimes\VN(\SU(2))}
: a_1,\dots, a_n \in \U(k)\right\} \geq cn, $$
 where the norm on $M_k\otimes\VN(\SU(2))$ is the usual (spatial) one?

Conventions: The constant and norms are real, and the matrices are complex.
Tuple length `n` is natural, `Fin n` indexes the tuple, and `ℕ+` indexes positive matrix
sizes. Mathlib's `Matrix.specialUnitaryGroup` and `Matrix.unitaryGroup` give SU(2) and the
unitary groups. The left regular representation acts on complex L² for normalized Haar
measure, and VN(SU(2)) is the von Neumann algebra it generates.
Representations are group homomorphisms into unitary matrices, continuous
in the usual finite-dimensional matrix topology. By Peter–Weyl, the spatial norm for the
left regular representation is the supremum of the block operator norms over the
continuous finite-dimensional unitary representations of SU(2). The blocks use
`Matrix.kronecker` and the Euclidean operator norm from `Matrix.Norms.L2Operator`.
The two infima range over the positive coefficient matrix sizes and the unitary
coefficient tuples of each size.

Not stated here: The suggested equivalence to the title, the probabilistic speculation,
the cb-Helson motivation, the two comparison results, and the exactness discussion and update.
-/

namespace OMA.S_mo_93179

open scoped Matrix.Norms.L2Operator

/-- Continuous unitary representations of SU(2) on a complex space of dimension `d`. -/
def ContinuousUnitaryRepresentation (d : ℕ+) :=
  { ρ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.unitaryGroup (Fin (d : ℕ)) ℂ //
    Continuous (fun g => (ρ g : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ)) }

/-- The spatial norm of the sum of the coefficient matrices tensored with the left
regular translations, expressed through the finite-dimensional representation blocks. -/
noncomputable def spatialNorm {n : ℕ} {k : ℕ+}
    (g : Fin n → Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (a : Fin n → Matrix.unitaryGroup (Fin (k : ℕ)) ℂ) : ℝ :=
  ⨆ (d : ℕ+) (ρ : ContinuousUnitaryRepresentation d),
    ‖∑ i, Matrix.kronecker
      (a i : Matrix (Fin (k : ℕ)) (Fin (k : ℕ)) ℂ)
      (ρ.val (g i) : Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) ℂ)‖

theorem main :
    ∃ c : ℝ, c ∈ Set.Ioc 0 1 ∧ ∀ n : ℕ,
      ∃ g : Fin n → Matrix.specialUnitaryGroup (Fin 2) ℂ,
        c * (n : ℝ) ≤
          ⨅ (k : ℕ+) (a : Fin n → Matrix.unitaryGroup (Fin (k : ℕ)) ℂ), spatialNorm g a := by
  sorry

end OMA.S_mo_93179
