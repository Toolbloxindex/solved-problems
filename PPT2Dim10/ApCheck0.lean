module

public import PPT2Dim10.CuCheck4

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pAp0 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (0+i)) = true := by decide +kernel
theorem pAp2 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (2+i)) = true := by decide +kernel
theorem pAp4 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (4+i)) = true := by decide +kernel
theorem pAp6 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (6+i)) = true := by decide +kernel
theorem pAp8 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (8+i)) = true := by decide +kernel
theorem pAp10 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (10+i)) = true := by decide +kernel
theorem pAp12 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (12+i)) = true := by decide +kernel
theorem pAp14 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (14+i)) = true := by decide +kernel
theorem pAp16 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (16+i)) = true := by decide +kernel
theorem pAp18 : every 2 (fun i => multTest 4096 308 2030 xf yc ac (18+i)) = true := by decide +kernel
end QCh
