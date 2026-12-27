module

public import CzabarkaDaryTree.Inducibility

/-!
# Concrete Non-Vacuity Control Theorems

This module proves explicit numerical control evaluations inside the Lean kernel,
confirming that `copyCount`, `density`, `treeFilter`, `strictInducibility`,
`dAryInducibility`, and `topoInducibility` are faithful, non-degenerate, and sharp
at `d >= 3`:
- `c(E_6^3, E_6^3) = 1` and `gamma(E_6^3, E_6^3) = 1`;
- `c(E_6^3, T_2^(3)) = 27`, `gamma(E_6^3, T_2^(3)) = 9/28`, and `c(E_6^3, T_3^(3)) = 46737`;
- `c(E_6^3, C_6) = 0` and `gamma(E_6^3, C_6) = 0` (`Iso` distinguishes 6-leaf trees);
- `i_2(E_6^3) = 0 != 15/121` (`d >= 3` is sharp);
- `augTree 4 _ 2` is strictly 4-ary with `13` leaves and `216` copies of `E_6^3`;
- Every class filter in Theorem 1(c) is `NeBot`.
-/

@[expose] public section

namespace CzabarkaDaryTree

open TopoTree

/-- `E_6^3` contains exactly one copy of itself. -/
theorem copyCount_E63_self : copyCount .E63 .E63 = 1 := by
  change copyCount .E63 (.node 3 (by omega) (fun _ => .C2)) = 1
  rw [copyCount_E63_node]
  have h1 : ∑ _i : Fin 3, copyCount .E63 .C2 = 0 := by
    refine Finset.sum_eq_zero (fun _ _ => ?_)
    exact copyCount_eq_zero_of_lt (by simp [C2_leafCount, E63_leafCount])
  have hp3 : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card s (by simpa using hcard)
    · rintro rfl
      simp
  rw [h1, hp3, Finset.sum_singleton]
  simp [C2_leafCount]

/-- `E_6^3` has density `1` in itself. -/
theorem density_E63_self : density .E63 .E63 = 1 := by
  unfold density
  rw [copyCount_E63_self, E63_leafCount, Nat.choose_self]
  norm_num

/-- On the 9-leaf complete ternary tree `T_2^(3)`, `c(E_6^3, T_2^(3)) = 27`. -/
theorem copyCount_E63_T2 : copyCount .E63 (completeTernary 2) = 27 := by
  have hreal : (copyCount .E63 (completeTernary 2) : ℝ) = 27 := by
    rw [completeTernary_copyCount_exact 2]
    norm_num
  exact_mod_cast hreal

/-- On the 9-leaf complete ternary tree `T_2^(3)`, `gamma(E_6^3, T_2^(3)) = 9/28`. -/
theorem density_E63_T2 : density .E63 (completeTernary 2) = 9 / 28 := by
  unfold density
  rw [copyCount_E63_T2, completeTernary_leafCount 2, E63_leafCount]
  have hch : Nat.choose (3 ^ 2) 6 = 84 := by decide
  rw [hch]
  norm_num

/-- On the 27-leaf complete ternary tree `T_3^(3)`, `c(E_6^3, T_3^(3)) = 46737`
(matching Table 2 of the manuscript). -/
theorem copyCount_E63_T3 : copyCount .E63 (completeTernary 3) = 46737 := by
  have hreal : (copyCount .E63 (completeTernary 3) : ℝ) = 46737 := by
    rw [completeTernary_copyCount_exact 3]
    norm_num
  exact_mod_cast hreal

/-- A 6-leaf star `C_6` contains `0` copies of `E_6^3` (`Iso` is non-trivial on 6-leaf trees). -/
theorem copyCount_E63_star6 : copyCount .E63 (.star 6 (by omega)) = 0 :=
  copyCount_E63_of_isStar (fun _ => rfl)

/-- A 6-leaf star `C_6` has `E_6^3`-density `0`. -/
theorem density_E63_star6 : density .E63 (.star 6 (by omega)) = 0 := by
  unfold density
  rw [copyCount_E63_star6]
  simp

/-- Sharpness of `d >= 3`: `i_2(E_6^3) = 0 != 15/121`. -/
theorem strictInducibility_two_E63_ne :
    strictInducibility 2 .E63 = 0 ∧ strictInducibility 2 .E63 ≠ 15 / 121 := by
  rw [strictInducibility_two_E63]
  exact ⟨rfl, by norm_num⟩

/-- Explicit strictly 4-ary witness check: `augTree 4 _ 2` is strictly 4-ary with `13` leaves
and `216` copies of `E_6^3`. -/
theorem augTree_d4_h2_control :
    (augTree 4 (by omega) 2).IsStrictlyDAry 4 ∧
    (augTree 4 (by omega) 2).leafCount = 13 ∧
    copyCount .E63 (augTree 4 (by omega) 2) = 216 := by
  refine ⟨augTree_isStrictlyDAry 4 (by omega) 2, ?_, ?_⟩
  · rw [augTree_leafCount_rec 4 (by omega) 1, augTree_leafCount_rec 4 (by omega) 0]
    simp [augTree, leafCount]
  · have hleaf1 : (augTree 4 (by omega) 1).leafCount = 4 := by
      rw [augTree_leafCount_rec 4 (by omega) 0]
      simp [augTree, leafCount]
    have hc1 : copyCount .E63 (augTree 4 (by omega) 1) = 0 :=
      copyCount_eq_zero_of_lt (by rw [hleaf1, E63_leafCount]; omega)
    rw [augTree_copyCount_rec 4 (by omega) 1, hc1, hleaf1]
    decide

/-- Every class filter used in Theorem 1(c) is non-trivial (`NeBot`). -/
theorem treeFilter_neBot_all {d : ℕ} (hd : 3 ≤ d) :
    (treeFilter (TopoTree.IsStrictlyDAry d)).NeBot ∧
    (treeFilter (TopoTree.IsDAry d)).NeBot ∧
    (treeFilter (fun _ => True)).NeBot :=
  ⟨treeFilter_isStrictlyDAry_neBot (by omega),
   treeFilter_isDAry_neBot (by omega),
   treeFilter_topo_neBot⟩

end CzabarkaDaryTree
