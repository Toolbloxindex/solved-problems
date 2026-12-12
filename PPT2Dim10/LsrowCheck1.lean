module

public import PPT2Dim10.LsrowCheck0

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lsRow20 : every 2 (fun i => rowTest 15360 4920 ls lc (20+i)) = true := by decide +kernel
theorem lsRow22 : every 2 (fun i => rowTest 15360 4920 ls lc (22+i)) = true := by decide +kernel
theorem lsRow24 : every 2 (fun i => rowTest 15360 4920 ls lc (24+i)) = true := by decide +kernel
theorem lsRow26 : every 2 (fun i => rowTest 15360 4920 ls lc (26+i)) = true := by decide +kernel
theorem lsRow28 : every 2 (fun i => rowTest 15360 4920 ls lc (28+i)) = true := by decide +kernel
theorem lsRow30 : every 2 (fun i => rowTest 15360 4920 ls lc (30+i)) = true := by decide +kernel
theorem lsRow32 : every 2 (fun i => rowTest 15360 4920 ls lc (32+i)) = true := by decide +kernel
theorem lsRow34 : every 2 (fun i => rowTest 15360 4920 ls lc (34+i)) = true := by decide +kernel
theorem lsRow36 : every 2 (fun i => rowTest 15360 4920 ls lc (36+i)) = true := by decide +kernel
theorem lsRow38 : every 2 (fun i => rowTest 15360 4920 ls lc (38+i)) = true := by decide +kernel
end QCh
