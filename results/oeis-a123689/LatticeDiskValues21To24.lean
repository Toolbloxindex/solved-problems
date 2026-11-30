import LatticeDiskCertificate

namespace A123689

open OMA.S_oeis_a123689

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value21 : a 21 = 332 := by
  exact verified 21 332 98 99 322 (fringe 21)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value22 : a 22 = 374 := by
  exact verified 22 374 0 1 357 (fringe 22)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value23 : a 23 = 408 := by
  exact verified 23 408 45 100 390 (fringe 23)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value24 : a 24 = 438 := by
  exact verified 24 438 0 1 424 (fringe 24)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

end A123689
