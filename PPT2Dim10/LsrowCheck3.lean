module

public import PPT2Dim10.LsrowCheck2

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem lsRow60 : every 2 (fun i => rowTest 15360 4920 ls lc (60+i)) = true := by decide +kernel
theorem lsRow62 : every 2 (fun i => rowTest 15360 4920 ls lc (62+i)) = true := by decide +kernel
theorem lsRow64 : every 2 (fun i => rowTest 15360 4920 ls lc (64+i)) = true := by decide +kernel
theorem lsRow66 : every 2 (fun i => rowTest 15360 4920 ls lc (66+i)) = true := by decide +kernel
theorem lsRow68 : every 2 (fun i => rowTest 15360 4920 ls lc (68+i)) = true := by decide +kernel
theorem lsRow70 : every 2 (fun i => rowTest 15360 4920 ls lc (70+i)) = true := by decide +kernel
theorem lsRow72 : every 2 (fun i => rowTest 15360 4920 ls lc (72+i)) = true := by decide +kernel
theorem lsRow74 : every 2 (fun i => rowTest 15360 4920 ls lc (74+i)) = true := by decide +kernel
theorem lsRow76 : every 2 (fun i => rowTest 15360 4920 ls lc (76+i)) = true := by decide +kernel
theorem lsRow78 : every 2 (fun i => rowTest 15360 4920 ls lc (78+i)) = true := by decide +kernel
end QCh
