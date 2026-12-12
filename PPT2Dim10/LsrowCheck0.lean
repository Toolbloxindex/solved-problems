module

public import PPT2Dim10.PackedRows

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lsRow0 : every 2 (fun i => rowTest 15360 4920 ls lc (0+i)) = true := by decide +kernel
theorem lsRow2 : every 2 (fun i => rowTest 15360 4920 ls lc (2+i)) = true := by decide +kernel
theorem lsRow4 : every 2 (fun i => rowTest 15360 4920 ls lc (4+i)) = true := by decide +kernel
theorem lsRow6 : every 2 (fun i => rowTest 15360 4920 ls lc (6+i)) = true := by decide +kernel
theorem lsRow8 : every 2 (fun i => rowTest 15360 4920 ls lc (8+i)) = true := by decide +kernel
theorem lsRow10 : every 2 (fun i => rowTest 15360 4920 ls lc (10+i)) = true := by decide +kernel
theorem lsRow12 : every 2 (fun i => rowTest 15360 4920 ls lc (12+i)) = true := by decide +kernel
theorem lsRow14 : every 2 (fun i => rowTest 15360 4920 ls lc (14+i)) = true := by decide +kernel
theorem lsRow16 : every 2 (fun i => rowTest 15360 4920 ls lc (16+i)) = true := by decide +kernel
theorem lsRow18 : every 2 (fun i => rowTest 15360 4920 ls lc (18+i)) = true := by decide +kernel
end QCh
