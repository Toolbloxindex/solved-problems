module

public import PPT2Dim10.SqCheck0

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pSq20 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (20+i)) = true := by decide +kernel
theorem pSq22 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (22+i)) = true := by decide +kernel
theorem pSq24 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (24+i)) = true := by decide +kernel
theorem pSq26 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (26+i)) = true := by decide +kernel
theorem pSq28 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (28+i)) = true := by decide +kernel
theorem pSq30 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (30+i)) = true := by decide +kernel
theorem pSq32 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (32+i)) = true := by decide +kernel
theorem pSq34 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (34+i)) = true := by decide +kernel
theorem pSq36 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (36+i)) = true := by decide +kernel
theorem pSq38 : every 2 (fun i => multTest 15360 100 4920 ls lc sc (38+i)) = true := by decide +kernel
end QCh
