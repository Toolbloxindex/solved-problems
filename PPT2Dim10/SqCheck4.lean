module

public import PPT2Dim10.SqCheck3

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pSq80 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (80+i)) = true := by decide +kernel
theorem pSq82 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (82+i)) = true := by decide +kernel
theorem pSq84 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (84+i)) = true := by decide +kernel
theorem pSq86 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (86+i)) = true := by decide +kernel
theorem pSq88 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (88+i)) = true := by decide +kernel
theorem pSq90 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (90+i)) = true := by decide +kernel
theorem pSq92 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (92+i)) = true := by decide +kernel
theorem pSq94 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (94+i)) = true := by decide +kernel
theorem pSq96 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (96+i)) = true := by decide +kernel
theorem pSq98 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (98+i)) = true := by decide +kernel
end QCh
