module

public import PosetNeighbors0311.GapBounds

@[expose] public section

namespace PosetNeighbors0311

/-!
# Pure-Kernel Displacement Invariant Certificate

Pure-`Nat` invariant potentials `phiTable 0 .. 14` and adaptive step witnesses
certifying `|i - h_i| <= 967967 / 1000000` across steps `j = 1 .. 14` via `rfl`.
-/

/-- Ceiling division `ceil(a / b)` on `Nat` (for `b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Upper bound on `1000 * ell` given `1000 * d < u_hi`. -/
def hUpperNat (u_hi : ℕ) : ℕ :=
  if u_hi ≤ 1599 then
    hTableLookup (if u_hi ≤ 792 then 0 else (u_hi - 790) / 3)
  else
    ceilDiv (100 * u_hi) 16

/-- Pure-`Nat` upper bound (in millionths) on `F_j` (plus central term at `j = 1`)
    over `t_{j-1} >= T / 1000` and `u_lo / 1000 <= d_j < u_hi / 1000`. -/
def edgeCostNat (j T u_lo u_hi : ℕ) : ℕ :=
  let r := T + 250
  let w_top := min u_hi (1000 * (j + 1) - T - u_lo)
  let base : ℕ :=
    if 430 < w_top then
      let w := w_top - 430
      if 3000 * (u_lo + r) < 20000 * w then
        let a := 20000 * w - 3000 * (u_lo + r)
        let ell := hUpperNat u_hi
        let c1 := ceilDiv (1000000 * a) (20000 * w)
        let c2 :=
          if 311 * ell ≤ 1000 * r then
            let b_pos := 1000 * r - 311 * ell
            ceilDiv (311000 * a) (a + 3 * b_pos)
          else
            let b_neg := 311 * ell - 1000 * r
            if b_neg ≤ 689000 then
              ceilDiv (311000000 * (ell - r)) (689 * ell)
            else
              311000 + ceilDiv (689000 * b_neg) (1000 * (u_lo + r) + b_neg)
        min c1 c2
      else 0
    else 0
  if j = 1 then base + (250000 - 37500000 / (u_hi - 430)) else base

/-- Evaluate a sorted step-function table `phi` at `t` (last entry with `T <= t`). -/
def evalPhiNat (phi : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  phi.foldl (fun acc p => if p.1 ≤ t then p.2 else acc) 0

/-- Check that `phi` is non-empty, starts at `T0`, has strictly increasing `T`,
    nondecreasing `V`, and every `V <= 967967`. -/
def checkPhiSorted : List (ℕ × ℕ) → Bool
  | [] => false
  | [(_, v)] => decide (v ≤ 967967)
  | (t1, v1) :: (t2, v2) :: rest =>
      decide (t1 < t2 ∧ v1 ≤ v2 ∧ v1 ≤ 967967) && checkPhiSorted ((t2, v2) :: rest)

def checkPhiTable (T0 : ℕ) (phi : List (ℕ × ℕ)) : Bool :=
  match phi with
  | [] => false
  | (t, _) :: _ => decide (t = T0) && checkPhiSorted phi

/-- Check a single row's adaptive `u`-partition `[u_lo, u_hi)` covering `[789, 1000*j - T]`. -/
def checkUSteps (j T old : ℕ) (nextPhi : List (ℕ × ℕ)) (u_lo : ℕ) : List ℕ → Bool
  | [] => decide (1000 * j < T + u_lo)
  | u_hi :: rest =>
      decide (u_lo < u_hi ∧ old + edgeCostNat j T u_lo u_hi ≤ evalPhiNat nextPhi (T + u_lo)) &&
      checkUSteps j T old nextPhi u_hi rest

/-- Check a list of `(T, old, u_his)` transitions against `prevPhi` and `nextPhi`. -/
def checkStepRows (j : ℕ) (nextPhi : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | (T, old) :: ps, u_his :: us =>
      checkUSteps j T old nextPhi 789 u_his && checkStepRows j nextPhi ps us
  | _, _ => false

def phiStep0 : List (ℕ × ℕ) := [
  (0, 0)
]

def phiStep1 : List (ℕ × ℕ) := [
  (789, 491250), (798, 497639), (807, 504079), (816, 510734), (825, 517736), (834, 525449),
  (840, 535849), (843, 537622), (846, 539400), (849, 541193), (855, 544791), (864, 550235),
  (876, 557710), (891, 566562), (897, 572943), (921, 582092), (963, 598293)
]

def phiStep2 : List (ℕ × ℕ) := [
  (1578, 652268), (1608, 672143), (1629, 690294), (1647, 700603), (1665, 710955), (1680, 720899),
  (1686, 729282), (1695, 734120), (1704, 739003), (1713, 744018), (1722, 749226), (1731, 754831),
  (1737, 761205), (1740, 762695), (1743, 764187), (1746, 765678), (1749, 767175), (1752, 768687),
  (1758, 771717), (1764, 774776), (1773, 779478), (1782, 784160), (1794, 790952), (1803, 794481),
  (1812, 797811), (1821, 801264), (1830, 804471), (1839, 807846), (1848, 810986), (1857, 814358),
  (1866, 817484), (1875, 820863), (1884, 823989), (1893, 827478), (1905, 832879), (1914, 837678),
  (1926, 843550), (1938, 848571), (1944, 852749), (1971, 861955)
]

def phiStep3 : List (ℕ × ℕ) := [
  (2367, 715202), (2463, 760751), (2514, 790534), (2559, 811641), (2595, 827742), (2622, 841088),
  (2646, 852599), (2664, 861379), (2676, 868408), (2691, 875135), (2706, 881233), (2718, 886387),
  (2727, 891333), (2733, 895230), (2736, 896930), (2742, 899491), (2748, 902019), (2754, 904547),
  (2760, 907057), (2766, 909551), (2772, 912054), (2778, 914607), (2781, 916260), (2784, 918294),
  (2787, 920282), (2790, 921525), (2793, 922994), (2796, 924215), (2799, 925677), (2802, 926899),
  (2805, 928363), (2808, 929576), (2811, 931034), (2814, 932238), (2817, 933689), (2820, 934897),
  (2823, 936340), (2826, 937541), (2829, 938991), (2832, 940197), (2835, 941642), (2838, 942843),
  (2841, 944285), (2847, 946942), (2853, 949593), (2859, 952261), (2868, 956152), (2877, 960388),
  (2886, 964188), (2901, 966221)
]

def phiStep4 : List (ℕ × ℕ) := [
  (3156, 815043), (3384, 879581), (3495, 916392), (3573, 946122), (3636, 967967)
]

def phiStep5 : List (ℕ × ℕ) := [
  (3945, 815043), (4173, 905616), (4284, 940025), (4362, 967553), (4425, 967967)
]

def phiStep6 : List (ℕ × ℕ) := [
  (4734, 831573), (4962, 926256), (5073, 959034), (5151, 967967)
]

def phiStep7 : List (ℕ × ℕ) := [
  (5523, 862700), (5751, 933905), (5862, 967967)
]

def phiStep8 : List (ℕ × ℕ) := [
  (6312, 888033), (6540, 954475), (6651, 967967)
]

def phiStep9 : List (ℕ × ℕ) := [
  (7101, 908868), (7329, 967967)
]

def phiStep10 : List (ℕ × ℕ) := [
  (7890, 926299), (8118, 967967)
]

def phiStep11 : List (ℕ × ℕ) := [
  (8679, 940866), (8907, 967967)
]

def phiStep12 : List (ℕ × ℕ) := [
  (9468, 953253), (9696, 967967)
]

def phiStep13 : List (ℕ × ℕ) := [
  (10257, 963990), (10485, 967967)
]

def phiStep14 : List (ℕ × ℕ) := [
  (11046, 967967)
]

def phiStep : ℕ → List (ℕ × ℕ)
  | 0 => phiStep0
  | 1 => phiStep1
  | 2 => phiStep2
  | 3 => phiStep3
  | 4 => phiStep4
  | 5 => phiStep5
  | 6 => phiStep6
  | 7 => phiStep7
  | 8 => phiStep8
  | 9 => phiStep9
  | 10 => phiStep10
  | 11 => phiStep11
  | 12 => phiStep12
  | 13 => phiStep13
  | 14 => phiStep14
  | _ => phiStep14

def uSteps1 : List (List ℕ) := [
  [798, 808, 818, 825, 834, 840, 843, 846, 851, 855, 864, 876, 891, 897, 921, 965, 1001]
]

def uSteps2 : List (List ℕ) := [
  [816, 819, 840, 858, 875, 876, 891, 897, 906, 918, 933, 964, 1023, 1128, 1212],
  [810, 834, 850, 867, 884, 897, 906, 919, 933, 966, 1026, 1116, 1203],
  [806, 829, 843, 860, 876, 891, 897, 906, 920, 935, 975, 1035, 1122, 1194],
  [801, 824, 840, 852, 869, 885, 897, 906, 920, 936, 978, 1038, 1110, 1185],
  [817, 838, 845, 861, 888, 897, 906, 921, 951, 993, 1041, 1113, 1176],
  [810, 832, 851, 867, 887, 897, 906, 925, 951, 989, 1035, 1076, 1161, 1167],
  [820, 834, 840, 853, 866, 881, 888, 894, 897, 900, 903, 906, 910, 914, 918, 926, 934, 948, 961, 981, 1012, 1036, 1050, 1059, 1080, 1143, 1161],
  [819, 834, 840, 851, 864, 879, 894, 897, 900, 903, 907, 911, 915, 922, 930, 944, 957, 978, 1008, 1034, 1047, 1053, 1071, 1134, 1158],
  [818, 832, 840, 861, 877, 891, 897, 900, 904, 908, 912, 919, 927, 940, 954, 974, 995, 1023, 1044, 1050, 1065, 1095, 1155],
  [816, 840, 860, 876, 891, 897, 901, 905, 909, 916, 924, 936, 950, 969, 990, 1020, 1041, 1047, 1056, 1086, 1152],
  [814, 838, 856, 872, 887, 897, 903, 910, 918, 930, 942, 962, 983, 1002, 1029, 1047, 1050, 1071, 1137, 1146],
  [822, 849, 873, 897, 901, 908, 909, 919, 932, 951, 970, 990, 1010, 1026, 1041, 1050, 1074, 1137],
  [827, 849, 873, 897, 906, 918, 935, 945, 964, 984, 1003, 1020, 1035, 1044, 1050, 1074, 1125],
  [831, 863, 891, 903, 919, 929, 938, 948, 965, 975, 993, 1011, 1021, 1034, 1041, 1048, 1068, 1110],
  [834, 864, 889, 897, 907, 916, 924, 933, 942, 951, 960, 969, 978, 987, 996, 1007, 1008, 1020, 1032, 1044, 1047, 1059, 1071, 1080, 1104],
  [840, 882, 903, 920, 936, 954, 972, 990, 1005, 1032, 1047, 1050, 1080],
  [861, 898, 929, 954, 990, 1029, 1038]
]

def uSteps3 : List (List ℕ) := [
  [872, 884, 885, 929, 935, 936, 976, 981, 1015, 1019, 1044, 1068, 1098, 1143, 1191, 1311, 1423],
  [859, 909, 951, 987, 1017, 1041, 1058, 1080, 1099, 1134, 1182, 1302, 1393],
  [848, 896, 931, 963, 967, 991, 994, 1015, 1017, 1035, 1047, 1060, 1062, 1077, 1092, 1107, 1134, 1163, 1196, 1326, 1372],
  [843, 889, 922, 952, 978, 1001, 1022, 1037, 1047, 1058, 1059, 1072, 1085, 1098, 1119, 1147, 1182, 1305, 1354],
  [838, 882, 913, 942, 966, 988, 1008, 1024, 1036, 1046, 1054, 1066, 1078, 1098, 1119, 1149, 1185, 1326, 1336],
  [869, 904, 932, 955, 976, 995, 1011, 1033, 1044, 1050, 1059, 1072, 1085, 1098, 1117, 1143, 1175, 1308, 1321],
  [863, 897, 923, 945, 965, 983, 998, 1011, 1022, 1032, 1041, 1047, 1051, 1055, 1056, 1061, 1062, 1067, 1068, 1073, 1074, 1079, 1080, 1086, 1092, 1098, 1107, 1120, 1134, 1152, 1185, 1315],
  [860, 896, 919, 940, 960, 978, 993, 1005, 1016, 1026, 1035, 1043, 1050, 1053, 1059, 1065, 1071, 1077, 1083, 1089, 1098, 1110, 1124, 1139, 1156, 1194, 1306],
  [857, 910, 935, 955, 972, 997, 1010, 1020, 1029, 1042, 1047, 1051, 1056, 1062, 1068, 1074, 1080, 1089, 1100, 1110, 1125, 1143, 1179, 1297],
  [855, 906, 931, 950, 967, 991, 1004, 1014, 1030, 1044, 1050, 1054, 1059, 1065, 1071, 1079, 1087, 1098, 1111, 1125, 1142, 1182, 1288],
  [852, 903, 941, 961, 984, 1006, 1024, 1038, 1047, 1050, 1056, 1062, 1070, 1077, 1087, 1097, 1107, 1121, 1135, 1164, 1279],
  [873, 918, 952, 978, 999, 1017, 1035, 1046, 1049, 1052, 1056, 1064, 1071, 1080, 1089, 1099, 1110, 1123, 1137, 1188, 1270],
  [869, 912, 945, 969, 990, 1008, 1022, 1031, 1038, 1042, 1046, 1047, 1050, 1053, 1056, 1059, 1062, 1065, 1068, 1071, 1074, 1077, 1080, 1083, 1086, 1090, 1093, 1096, 1099, 1103, 1106, 1110, 1116, 1123, 1131, 1161, 1264],
  [868, 911, 944, 968, 989, 1006, 1020, 1032, 1041, 1047, 1050, 1053, 1056, 1059, 1062, 1065, 1068, 1071, 1074, 1077, 1081, 1084, 1087, 1090, 1094, 1097, 1100, 1104, 1107, 1113, 1120, 1128, 1152, 1251, 1261],
  [867, 910, 943, 966, 987, 1004, 1018, 1031, 1039, 1044, 1050, 1054, 1056, 1060, 1062, 1066, 1068, 1072, 1075, 1078, 1081, 1084, 1087, 1091, 1094, 1098, 1104, 1110, 1117, 1125, 1143, 1218, 1258],
  [867, 909, 941, 965, 985, 1002, 1020, 1033, 1041, 1047, 1051, 1054, 1057, 1060, 1063, 1066, 1069, 1072, 1076, 1079, 1082, 1085, 1088, 1091, 1095, 1101, 1107, 1114, 1122, 1131, 1179, 1255],
  [866, 908, 940, 963, 984, 1006, 1023, 1035, 1044, 1050, 1055, 1058, 1061, 1064, 1067, 1070, 1073, 1076, 1079, 1082, 1086, 1092, 1098, 1105, 1112, 1119, 1128, 1173, 1252],
  [865, 907, 939, 971, 990, 1011, 1025, 1034, 1044, 1050, 1055, 1059, 1064, 1067, 1071, 1076, 1080, 1086, 1092, 1096, 1102, 1109, 1116, 1125, 1167, 1249],
  [864, 918, 957, 978, 1003, 1021, 1034, 1044, 1050, 1056, 1062, 1068, 1074, 1080, 1086, 1090, 1096, 1103, 1110, 1119, 1152, 1243],
  [862, 916, 954, 982, 1004, 1022, 1036, 1047, 1054, 1060, 1066, 1072, 1078, 1084, 1091, 1097, 1104, 1113, 1128, 1188, 1237],
  [877, 927, 960, 991, 1011, 1030, 1044, 1052, 1058, 1064, 1070, 1076, 1083, 1089, 1095, 1104, 1115, 1161, 1228],
  [875, 923, 955, 988, 1010, 1030, 1044, 1053, 1062, 1068, 1074, 1080, 1087, 1096, 1106, 1131, 1197, 1219],
  [871, 927, 964, 993, 1019, 1037, 1047, 1056, 1063, 1069, 1075, 1083, 1093, 1103, 1110, 1155, 1207],
  [869, 924, 967, 997, 1024, 1043, 1052, 1063, 1069, 1078, 1088, 1097, 1098, 1119, 1185, 1198],
  [882, 939, 980, 1013, 1038, 1052, 1064, 1073, 1083, 1092, 1104, 1158, 1189],
  [880, 937, 981, 1017, 1044, 1059, 1076, 1086, 1092, 1122, 1180],
  [879, 942, 989, 1026, 1050, 1071, 1086, 1110, 1171],
  [889, 953, 1001, 1037, 1058, 1076, 1082, 1107, 1162],
  [888, 957, 1008, 1044, 1070, 1077, 1101, 1153],
  [896, 962, 1014, 1049, 1071, 1086, 1144],
  [895, 966, 1021, 1059, 1068, 1098, 1135],
  [900, 971, 1024, 1056, 1064, 1098, 1126],
  [898, 974, 1029, 1057, 1080, 1117],
  [903, 982, 1036, 1054, 1089, 1108],
  [906, 987, 1043, 1050, 1095, 1096],
  [903, 985, 1038, 1046, 1083, 1087],
  [906, 989, 1035, 1044, 1075],
  [912, 994, 1032, 1050, 1063],
  [913, 994, 1027, 1041, 1057],
  [920, 1007, 1021, 1030]
]

def uSteps4 : List (List ℕ) := [
  [1060, 1219, 1479, 1634],
  [1016, 1145, 1311, 1538],
  [988, 1165, 1305, 1487],
  [973, 1134, 1257, 1442],
  [1035, 1173, 1239, 1406],
  [1023, 1192, 1353, 1379],
  [1012, 1176, 1314, 1355],
  [1005, 1162, 1233, 1337],
  [999, 1152, 1171, 1325],
  [994, 1142, 1162, 1310],
  [1032, 1140, 1164, 1295],
  [1028, 1133, 1148, 1283],
  [1023, 1126, 1141, 1263, 1274],
  [1019, 1121, 1135, 1191, 1268],
  [1018, 1119, 1133, 1182, 1265],
  [1016, 1116, 1130, 1182, 1259],
  [1014, 1113, 1127, 1182, 1253],
  [1012, 1110, 1124, 1182, 1247],
  [1010, 1107, 1121, 1182, 1241],
  [1008, 1104, 1118, 1185, 1235],
  [1006, 1101, 1115, 1185, 1229],
  [1004, 1098, 1112, 1188, 1223],
  [1003, 1096, 1110, 1176, 1220],
  [1035, 1099, 1108, 1155, 1217],
  [1033, 1096, 1105, 1107, 1149, 1214],
  [1032, 1095, 1104, 1107, 1179, 1211],
  [1031, 1093, 1102, 1104, 1149, 1208],
  [1030, 1092, 1101, 1104, 1182, 1205],
  [1029, 1091, 1100, 1116, 1202],
  [1028, 1089, 1098, 1101, 1185, 1199],
  [1026, 1088, 1097, 1119, 1196],
  [1026, 1087, 1095, 1104, 1193],
  [1024, 1085, 1094, 1122, 1190],
  [1023, 1084, 1093, 1149, 1187],
  [1022, 1082, 1091, 1131, 1184],
  [1021, 1081, 1090, 1158, 1181],
  [1020, 1080, 1088, 1140, 1178],
  [1019, 1078, 1087, 1170, 1175],
  [1018, 1077, 1086, 1172],
  [1017, 1076, 1085, 1169],
  [1016, 1074, 1083, 1166],
  [1015, 1073, 1082, 1163],
  [1014, 1072, 1080, 1160],
  [1037, 1073, 1078, 1154],
  [1035, 1071, 1119, 1148],
  [1032, 1068, 1142],
  [1029, 1065, 1133],
  [1026, 1061, 1124],
  [1023, 1057, 1115],
  [1022, 1057, 1100]
]

def uSteps5 : List (List ℕ) := [
  [1059, 1234, 1399, 1420, 1423, 1434, 1473, 1599, 1845],
  [1129, 1284, 1305, 1308, 1311, 1332, 1557, 1617],
  [1143, 1238, 1252, 1278, 1506],
  [1152, 1206, 1214, 1335, 1428],
  [1131, 1182, 1365]
]

def uSteps6 : List (List ℕ) := [
  [1202, 1550, 1599, 2056],
  [1245, 1390, 1410, 1413, 1416, 1464, 1828],
  [1260, 1344, 1357, 1365, 1599, 1717],
  [1240, 1308, 1318, 1599, 1639],
  [1249, 1318, 1576]
]

def uSteps7 : List (List ℕ) := [
  [1354, 1600, 1630, 1633, 1640, 1675, 1852, 2267],
  [1344, 1494, 1516, 1519, 1554, 2039],
  [1363, 1449, 1462, 1464, 1599, 1928],
  [1358, 1443, 1850]
]

def uSteps8 : List (List ℕ) := [
  [1469, 1705, 1735, 1739, 1755, 1878, 2478],
  [1494, 1607, 1623, 1626, 1722, 2250],
  [1465, 1566, 2139]
]

def uSteps9 : List (List ℕ) := [
  [1583, 1809, 1840, 1844, 1857, 2006, 2689],
  [1599, 1711, 1728, 1731, 1916, 2461],
  [1583, 1702, 2350]
]

def uSteps10 : List (List ℕ) := [
  [1687, 1913, 1945, 1949, 1954, 2038, 2900],
  [1685, 1819, 1839, 2672]
]

def uSteps11 : List (List ℕ) := [
  [1803, 2019, 2050, 2054, 2055, 2064, 2294, 3111],
  [1803, 1955, 2883]
]

def uSteps12 : List (List ℕ) := [
  [1920, 2126, 2156, 2160, 2163, 2287, 3322],
  [1921, 2091, 3094]
]

def uSteps13 : List (List ℕ) := [
  [2036, 2233, 2262, 2266, 2347, 3533],
  [2040, 2227, 3305]
]

def uSteps14 : List (List ℕ) := [
  [2136, 2338, 2368, 2372, 2982, 3744],
  [2158, 3516]
]

theorem phiStep_sorted_ok : ∀ j : Fin 15, checkPhiTable (789 * j.val) (phiStep j.val) = true := by
  decide

theorem step_cert_1_ok : checkStepRows 1 phiStep1 phiStep0 uSteps1 = true := by rfl
theorem step_cert_2_ok : checkStepRows 2 phiStep2 phiStep1 uSteps2 = true := by rfl
theorem step_cert_5_ok : checkStepRows 5 phiStep5 phiStep4 uSteps5 = true := by rfl
theorem step_cert_6_ok : checkStepRows 6 phiStep6 phiStep5 uSteps6 = true := by rfl
theorem step_cert_7_ok : checkStepRows 7 phiStep7 phiStep6 uSteps7 = true := by rfl
theorem step_cert_8_ok : checkStepRows 8 phiStep8 phiStep7 uSteps8 = true := by rfl
theorem step_cert_9_ok : checkStepRows 9 phiStep9 phiStep8 uSteps9 = true := by rfl
theorem step_cert_10_ok : checkStepRows 10 phiStep10 phiStep9 uSteps10 = true := by rfl
theorem step_cert_11_ok : checkStepRows 11 phiStep11 phiStep10 uSteps11 = true := by rfl
theorem step_cert_12_ok : checkStepRows 12 phiStep12 phiStep11 uSteps12 = true := by rfl
theorem step_cert_13_ok : checkStepRows 13 phiStep13 phiStep12 uSteps13 = true := by rfl
theorem step_cert_14_ok : checkStepRows 14 phiStep14 phiStep13 uSteps14 = true := by rfl

private lemma checkStepRows_append (j : ℕ) (nextPhi : List (ℕ × ℕ))
    (ps1 ps2 : List (ℕ × ℕ)) (us1 us2 : List (List ℕ))
    (h1 : checkStepRows j nextPhi ps1 us1 = true)
    (h2 : checkStepRows j nextPhi ps2 us2 = true) :
    checkStepRows j nextPhi (ps1 ++ ps2) (us1 ++ us2) = true := by
  induction ps1 generalizing us1 with
  | nil => cases us1 with | nil => exact h2 | cons _ _ => simp [checkStepRows] at h1
  | cons p ps1 ih =>
    cases us1 with
    | nil => simp [checkStepRows] at h1
    | cons u us1 =>
      simp only [List.cons_append, checkStepRows, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih us1 h1.2⟩

private theorem step_cert_3_part0 : checkStepRows 3 phiStep3 ((phiStep2.drop 0).take 10) ((uSteps3.drop 0).take 10) = true := by rfl
private theorem step_cert_3_part1 : checkStepRows 3 phiStep3 ((phiStep2.drop 10).take 10) ((uSteps3.drop 10).take 10) = true := by rfl
private theorem step_cert_3_part2 : checkStepRows 3 phiStep3 ((phiStep2.drop 20).take 10) ((uSteps3.drop 20).take 10) = true := by rfl
private theorem step_cert_3_part3 : checkStepRows 3 phiStep3 ((phiStep2.drop 30).take 10) ((uSteps3.drop 30).take 10) = true := by rfl
theorem step_cert_3_ok : checkStepRows 3 phiStep3 phiStep2 uSteps3 = true := by
  have hp : phiStep2 = ((phiStep2.drop 0).take 10) ++ ((phiStep2.drop 10).take 10) ++ ((phiStep2.drop 20).take 10) ++ ((phiStep2.drop 30).take 10) := by rfl
  have hu : uSteps3 = ((uSteps3.drop 0).take 10) ++ ((uSteps3.drop 10).take 10) ++ ((uSteps3.drop 20).take 10) ++ ((uSteps3.drop 30).take 10) := by rfl
  rw [hp, hu]
  exact checkStepRows_append 3 phiStep3 _ _ _ _ (checkStepRows_append 3 phiStep3 _ _ _ _ (checkStepRows_append 3 phiStep3 _ _ _ _ (step_cert_3_part0) step_cert_3_part1) step_cert_3_part2) step_cert_3_part3

private theorem step_cert_4_part0 : checkStepRows 4 phiStep4 ((phiStep3.drop 0).take 10) ((uSteps4.drop 0).take 10) = true := by rfl
private theorem step_cert_4_part1 : checkStepRows 4 phiStep4 ((phiStep3.drop 10).take 10) ((uSteps4.drop 10).take 10) = true := by rfl
private theorem step_cert_4_part2 : checkStepRows 4 phiStep4 ((phiStep3.drop 20).take 10) ((uSteps4.drop 20).take 10) = true := by rfl
private theorem step_cert_4_part3 : checkStepRows 4 phiStep4 ((phiStep3.drop 30).take 10) ((uSteps4.drop 30).take 10) = true := by rfl
private theorem step_cert_4_part4 : checkStepRows 4 phiStep4 ((phiStep3.drop 40).take 10) ((uSteps4.drop 40).take 10) = true := by rfl
theorem step_cert_4_ok : checkStepRows 4 phiStep4 phiStep3 uSteps4 = true := by
  have hp : phiStep3 = ((phiStep3.drop 0).take 10) ++ ((phiStep3.drop 10).take 10) ++ ((phiStep3.drop 20).take 10) ++ ((phiStep3.drop 30).take 10) ++ ((phiStep3.drop 40).take 10) := by rfl
  have hu : uSteps4 = ((uSteps4.drop 0).take 10) ++ ((uSteps4.drop 10).take 10) ++ ((uSteps4.drop 20).take 10) ++ ((uSteps4.drop 30).take 10) ++ ((uSteps4.drop 40).take 10) := by rfl
  rw [hp, hu]
  exact checkStepRows_append 4 phiStep4 _ _ _ _ (checkStepRows_append 4 phiStep4 _ _ _ _ (checkStepRows_append 4 phiStep4 _ _ _ _ (checkStepRows_append 4 phiStep4 _ _ _ _ (step_cert_4_part0) step_cert_4_part1) step_cert_4_part2) step_cert_4_part3) step_cert_4_part4

theorem all_step_certs_ok (j : ℕ) (hj1 : 1 ≤ j) (hj14 : j ≤ 14) :
    ∃ us : List (List ℕ), checkStepRows j (phiStep j) (phiStep (j - 1)) us = true := by
  interval_cases j
  · exact ⟨uSteps1, step_cert_1_ok⟩
  · exact ⟨uSteps2, step_cert_2_ok⟩
  · exact ⟨uSteps3, step_cert_3_ok⟩
  · exact ⟨uSteps4, step_cert_4_ok⟩
  · exact ⟨uSteps5, step_cert_5_ok⟩
  · exact ⟨uSteps6, step_cert_6_ok⟩
  · exact ⟨uSteps7, step_cert_7_ok⟩
  · exact ⟨uSteps8, step_cert_8_ok⟩
  · exact ⟨uSteps9, step_cert_9_ok⟩
  · exact ⟨uSteps10, step_cert_10_ok⟩
  · exact ⟨uSteps11, step_cert_11_ok⟩
  · exact ⟨uSteps12, step_cert_12_ok⟩
  · exact ⟨uSteps13, step_cert_13_ok⟩
  · exact ⟨uSteps14, step_cert_14_ok⟩

end PosetNeighbors0311
