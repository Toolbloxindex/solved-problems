module

public import PPT2Dim10.PackedProducts

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
noncomputable def cc : ℕ → ℕ := makeProduct% 2
noncomputable def cs := decode55 14144 cc
end QCh
