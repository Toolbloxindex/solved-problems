import LatticeDiskCertificate

namespace A123689

open OMA.S_oeis_a123689

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value25 : a 25 = 484 := by
  exact verified 25 484 50 100 465 (fringe 25)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value26 : a 26 = 522 := by
  exact verified 26 522 0 1 504 (fringe 26)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value27 : a 27 = 560 := by
  exact verified 27 560 99 99 545 (fringe 27)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem value28 : a 28 = 608 := by
  exact verified 28 608 0 25 585 (fringe 28)
    (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

end A123689
