module

public import PPT2Dim10.CuCheck1

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pCu40 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (40+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu42 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (42+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu44 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (44+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu46 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (46+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu48 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (48+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu50 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (50+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu52 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (52+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu54 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (54+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu56 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (56+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu58 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (58+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
end QCh
