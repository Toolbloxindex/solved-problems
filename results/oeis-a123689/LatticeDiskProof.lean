import LatticeDiskValues21To24
import LatticeDiskValues25To28
import LatticeDiskValues29To32
import LatticeDiskValues33To36
import LatticeDiskValues37To40

open A123689 OMA.S_oeis_a123689

theorem OMA.solution : (List.range' 21 20).map a =
    [332, 374, 408, 438, 484, 522, 560, 608, 648, 698, 740, 794, 846, 894, 952,
     1006, 1060, 1124, 1184, 1248] := by
  change [a 21, a 22, a 23, a 24, a 25, a 26, a 27, a 28, a 29, a 30,
    a 31, a 32, a 33, a 34, a 35, a 36, a 37, a 38, a 39, a 40] =
    [332, 374, 408, 438, 484, 522, 560, 608, 648, 698, 740, 794, 846, 894, 952, 1006,
      1060, 1124, 1184, 1248]
  rw [value21, value22, value23, value24, value25, value26, value27, value28, value29,
    value30, value31, value32, value33, value34, value35, value36, value37, value38,
    value39, value40]
