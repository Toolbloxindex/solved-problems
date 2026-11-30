import LatticeDiskCertificate

namespace A123689

open OMA.S_oeis_a123689

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value33 : a 33 = 846 := by
  exact verified 33 846 25 100 819 (fringe 33)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value34 : a 34 = 894 := by
  exact verified 34 894 0 1 872 (fringe 34)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value35 : a 35 = 952 := by
  exact verified 35 952 99 99 928 (fringe 35)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value36 : a 36 = 1006 := by
  exact verified 36 1006 0 1 977 (fringe 36)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

end A123689
