module

public import PPT2Dim10.PackedCube

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pSq0 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (0+i)) = true := by decide +kernel
theorem pSq2 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (2+i)) = true := by decide +kernel
theorem pSq4 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (4+i)) = true := by decide +kernel
theorem pSq6 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (6+i)) = true := by decide +kernel
theorem pSq8 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (8+i)) = true := by decide +kernel
theorem pSq10 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (10+i)) = true := by decide +kernel
theorem pSq12 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (12+i)) = true := by decide +kernel
theorem pSq14 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (14+i)) = true := by decide +kernel
theorem pSq16 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (16+i)) = true := by decide +kernel
theorem pSq18 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (18+i)) = true := by decide +kernel
end QCh
