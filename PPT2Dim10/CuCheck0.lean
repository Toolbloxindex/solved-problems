module

public import PPT2Dim10.SqCheck4

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

-- Verify each wide row separately to bound the kernel reduction cache.
theorem checkTwoRows {f : ℕ → Bool} (h₀ : f 0 = true) (h₁ : f 1 = true) :
    every 2 f = true :=
  Bool.and_eq_true_iff.mpr ⟨h₁, Bool.and_eq_true_iff.mpr ⟨h₀, rfl⟩⟩

theorem pCu0 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (0+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu2 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (2+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu4 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (4+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu6 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (6+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu8 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (8+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu10 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (10+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu12 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (12+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu14 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (14+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu16 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (16+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu18 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (18+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
end QCh
