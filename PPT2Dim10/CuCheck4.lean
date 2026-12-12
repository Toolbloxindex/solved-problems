module

public import PPT2Dim10.CuCheck3

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pCu80 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (80+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu82 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (82+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu84 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (84+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu86 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (86+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu88 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (88+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu90 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (90+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu92 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (92+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu94 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (94+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu96 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (96+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu98 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (98+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
end QCh
