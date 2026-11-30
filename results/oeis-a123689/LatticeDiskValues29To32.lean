import LatticeDiskCertificate

namespace A123689

open OMA.S_oeis_a123689

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value29 : a 29 = 648 := by
  exact verified 29 648 99 99 628 (fringe 29)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value30 : a 30 = 698 := by
  exact verified 30 698 0 97 675 (fringe 30)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value31 : a 31 = 740 := by
  exact verified 31 740 99 99 719 (fringe 31)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value32 : a 32 = 794 := by
  exact verified 32 794 0 1 770 (fringe 32)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

end A123689
