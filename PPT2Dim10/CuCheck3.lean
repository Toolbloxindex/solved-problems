module

public import PPT2Dim10.CuCheck2

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pCu60 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (60+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu62 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (62+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu64 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (64+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu66 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (66+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu68 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (68+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu70 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (70+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu72 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (72+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu74 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (74+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu76 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (76+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
theorem pCu78 : every 2 (fun i => multTest 15360 100 9850 ss lc cc (78+i)) = true := by
  apply checkTwoRows
  all_goals as_aux_lemma => decide +kernel
end QCh
