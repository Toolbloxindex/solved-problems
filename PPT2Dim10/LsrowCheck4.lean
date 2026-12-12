module

public import PPT2Dim10.LsrowCheck3

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lsRow80 : every 2 (fun i => rowTest 15360 4920 ls lc (80+i)) = true := by decide +kernel
theorem lsRow82 : every 2 (fun i => rowTest 15360 4920 ls lc (82+i)) = true := by decide +kernel
theorem lsRow84 : every 2 (fun i => rowTest 15360 4920 ls lc (84+i)) = true := by decide +kernel
theorem lsRow86 : every 2 (fun i => rowTest 15360 4920 ls lc (86+i)) = true := by decide +kernel
theorem lsRow88 : every 2 (fun i => rowTest 15360 4920 ls lc (88+i)) = true := by decide +kernel
theorem lsRow90 : every 2 (fun i => rowTest 15360 4920 ls lc (90+i)) = true := by decide +kernel
theorem lsRow92 : every 2 (fun i => rowTest 15360 4920 ls lc (92+i)) = true := by decide +kernel
theorem lsRow94 : every 2 (fun i => rowTest 15360 4920 ls lc (94+i)) = true := by decide +kernel
theorem lsRow96 : every 2 (fun i => rowTest 15360 4920 ls lc (96+i)) = true := by decide +kernel
theorem lsRow98 : every 2 (fun i => rowTest 15360 4920 ls lc (98+i)) = true := by decide +kernel
end QCh
