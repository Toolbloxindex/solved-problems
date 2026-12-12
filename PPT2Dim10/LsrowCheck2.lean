module

public import PPT2Dim10.LsrowCheck1

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lsRow40 : every 2 (fun i => rowTest 15360 4920 ls lc (40+i)) = true := by decide +kernel
theorem lsRow42 : every 2 (fun i => rowTest 15360 4920 ls lc (42+i)) = true := by decide +kernel
theorem lsRow44 : every 2 (fun i => rowTest 15360 4920 ls lc (44+i)) = true := by decide +kernel
theorem lsRow46 : every 2 (fun i => rowTest 15360 4920 ls lc (46+i)) = true := by decide +kernel
theorem lsRow48 : every 2 (fun i => rowTest 15360 4920 ls lc (48+i)) = true := by decide +kernel
theorem lsRow50 : every 2 (fun i => rowTest 15360 4920 ls lc (50+i)) = true := by decide +kernel
theorem lsRow52 : every 2 (fun i => rowTest 15360 4920 ls lc (52+i)) = true := by decide +kernel
theorem lsRow54 : every 2 (fun i => rowTest 15360 4920 ls lc (54+i)) = true := by decide +kernel
theorem lsRow56 : every 2 (fun i => rowTest 15360 4920 ls lc (56+i)) = true := by decide +kernel
theorem lsRow58 : every 2 (fun i => rowTest 15360 4920 ls lc (58+i)) = true := by decide +kernel
end QCh
