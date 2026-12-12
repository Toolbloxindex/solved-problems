module

public import PPT2Dim10.SqCheck1

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pSq40 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (40+i)) = true := by decide +kernel
theorem pSq42 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (42+i)) = true := by decide +kernel
theorem pSq44 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (44+i)) = true := by decide +kernel
theorem pSq46 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (46+i)) = true := by decide +kernel
theorem pSq48 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (48+i)) = true := by decide +kernel
theorem pSq50 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (50+i)) = true := by decide +kernel
theorem pSq52 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (52+i)) = true := by decide +kernel
theorem pSq54 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (54+i)) = true := by decide +kernel
theorem pSq56 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (56+i)) = true := by decide +kernel
theorem pSq58 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (58+i)) = true := by decide +kernel
end QCh
