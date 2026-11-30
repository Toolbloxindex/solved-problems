import LatticeDiskCertificate

namespace A123689

open OMA.S_oeis_a123689

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value37 : a 37 = 1060 := by
  exact verified 37 1060 99 100 1036 (fringe 37)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value38 : a 38 = 1124 := by
  exact verified 38 1124 0 17 1090 (fringe 38)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value39 : a 39 = 1184 := by
  exact verified 39 1184 89 99 1155 (fringe 39)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value40 : a 40 = 1248 := by
  exact verified 40 1248 0 73 1216 (fringe 40)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

end A123689
