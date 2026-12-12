module

public import PPT2Dim10.PackedRows

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
noncomputable def sc : ℕ → ℕ := makeProduct% 0
noncomputable def ac : ℕ → ℕ := makeProduct% 1
noncomputable def ss := decode 15360 sc
noncomputable def ap := decode 4096 ac
end QCh
