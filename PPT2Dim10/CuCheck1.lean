module

public import PPT2Dim10.CuCheck0

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pCu20 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (20+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu22 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (22+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu24 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (24+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu26 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (26+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu28 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (28+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu30 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (30+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu32 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (32+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu34 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (34+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu36 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (36+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu38 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (38+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
end QCh
