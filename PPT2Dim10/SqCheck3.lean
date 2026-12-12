module

public import PPT2Dim10.SqCheck2

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pSq60 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (60+i)) = true := by decide +kernel
theorem pSq62 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (62+i)) = true := by decide +kernel
theorem pSq64 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (64+i)) = true := by decide +kernel
theorem pSq66 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (66+i)) = true := by decide +kernel
theorem pSq68 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (68+i)) = true := by decide +kernel
theorem pSq70 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (70+i)) = true := by decide +kernel
theorem pSq72 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (72+i)) = true := by decide +kernel
theorem pSq74 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (74+i)) = true := by decide +kernel
theorem pSq76 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (76+i)) = true := by decide +kernel
theorem pSq78 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (78+i)) = true := by decide +kernel
end QCh
