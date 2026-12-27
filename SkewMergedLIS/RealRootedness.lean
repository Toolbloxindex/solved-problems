module

public import SkewMergedLIS.LogConcavity
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Exact Real-Rootedness Threshold at `n = 29` (Theorem 1.3)

This module proves **Theorem 1.3** (the exact real-rootedness threshold for the skew-merged LIS
polynomials `L_n(x) = lisPoly ℝ n`):
1. **Verified coefficient tables for `1 ≤ n ≤ 29`** (`pascalRowTable`, `lisRowTable`),
   kernel-verified step-by-step against Pascal's recurrence and `lisPoly_recurrence` (Theorem 1.1).
2. **Laguerre's inequality** (`laguerreExpr_nonneg_of_splits`): every polynomial splitting over `ℝ`
   satisfies `P'(x)^2 - P(x) P''(x) ≥ 0` for all `x ∈ ℝ`, proved via `Submonoid.closure_induction`
   on `Polynomial.Splits`.
3. **Failure of real-rootedness at `n = 29`** (`lisPoly_29_not_splits`): certified in the kernel
   by evaluating Laguerre's expression on `L_29` at `x = -1 / 43` via tail-recursive integer
   homogeneous Horner arithmetic (`evalHom`).
4. **Exact real root counts and squarefreeness via IVT sign alternation**:
   - For EVERY `1 ≤ n ≤ 28`, `lisPoly ℝ n` splits completely over `ℝ`, is squarefree, and has
     exact `n` distinct real roots (`0` and `n - 1` strictly negative).
   - At `n = 29`, `lisPoly ℝ 29` does NOT split over `ℝ`, is squarefree, has exact `27` distinct
     real roots (`0` and `26` strictly negative), and has exact `1` non-real complex-conjugate
     root pair `{z, conj z}`.
-/

@[expose] public section

namespace SkewMergedLIS

open Polynomial

/-! ## 1. Degree, Monicity, and Kernel-Verified Coefficient Tables (`1 ≤ n ≤ 29`) -/

lemma skewMergedLisCount_self (n : ℕ) (hn : 1 ≤ n) : skewMergedLisCount n n = 1 := by
  have h2 := two_coloring_identity n n hn hn le_rfl
  have hch0 : (n - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hmk0 : markedCount (n - 1) n = 0 := markedCount_eq_zero_of_gt (by omega)
  rw [hch0, hmk0] at h2
  simp only [Nat.choose_self, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at h2
  omega

lemma lisPoly_natDegree_and_monic (n : ℕ) (hn : 1 ≤ n) :
    (lisPoly ℝ n).natDegree = n ∧ (lisPoly ℝ n).Monic := by
  have hdeg_le : (lisPoly ℝ n).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [lisPoly_coeff_eq ℝ hn k, skewMergedLisCount_eq_zero_of_gt hk, Nat.cast_zero]
  have hcoeff_n : (lisPoly ℝ n).coeff n = 1 := by
    rw [lisPoly_coeff_eq ℝ hn n, skewMergedLisCount_self n hn, Nat.cast_one]
  have hdeg_ge : n ≤ (lisPoly ℝ n).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact one_ne_zero)
  have hdeg : (lisPoly ℝ n).natDegree = n := le_antisymm hdeg_le hdeg_ge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_n]

lemma lisPoly_ne_zero (n : ℕ) (hn : 1 ≤ n) : lisPoly ℝ n ≠ 0 :=
  (lisPoly_natDegree_and_monic n hn).2.ne_zero

/-- Next-row helper for Pascal's triangle in O(n) time. -/
def nextPascalRowAux : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => (a + b) :: nextPascalRowAux (b :: rest)

/-- Next row of Pascal's triangle. -/
def nextPascalRow (row : List ℕ) : List ℕ :=
  1 :: nextPascalRowAux row

lemma nextPascalRowAux_getD (row : List ℕ) (k : ℕ) :
    (nextPascalRowAux row).getD k 0 = row.getD k 0 + row.getD (k + 1) 0 := by
  induction row generalizing k with
  | nil => simp [nextPascalRowAux]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases k with
      | zero => simp [nextPascalRowAux]
      | succ k' => simp [nextPascalRowAux]
    | cons b rest' =>
      cases k with
      | zero => simp [nextPascalRowAux]
      | succ k' =>
        simp only [nextPascalRowAux, List.getD_cons_succ]
        exact ih k'

/-- Integer square helper for computable polynomial coefficients. -/
def sqZ (x : ℕ) : ℤ := (x : ℤ) * (x : ℤ)

/-- One-step coefficient recurrence for `Q_n(x) = L_n(x) / x` derived from `lisPoly_recurrence`. -/
def nextLisRow (n : ℕ) (prevL : List ℤ) (h2 h1 h0 : List ℕ) : List ℤ :=
  (List.range n).map fun j =>
    prevL.getD j 0 + (if j = 0 then 0 else prevL.getD (j - 1) 0) +
      sqZ (h0.getD (j + 1) 0) - 2 * sqZ (h1.getD (j + 1) 0) - sqZ (h1.getD j 0) +
      sqZ (h2.getD (j + 1) 0) - sqZ (h2.getD j 0)

lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (j : ℕ) (d : α) :
    ((List.range n).map f).getD j d = if j < n then f j else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with hj
  · rw [List.getElem?_eq_getElem (by simp [hj])]; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- Tabulated Pascal rows `0..29` (verified step-by-step against `nextPascalRow` below). -/
def pascalRowTable : ℕ → List ℕ
  | 0 => [1]
  | 1 => [1, 1]
  | 2 => [1, 2, 1]
  | 3 => [1, 3, 3, 1]
  | 4 => [1, 4, 6, 4, 1]
  | 5 => [1, 5, 10, 10, 5, 1]
  | 6 => [1, 6, 15, 20, 15, 6, 1]
  | 7 => [1, 7, 21, 35, 35, 21, 7, 1]
  | 8 => [1, 8, 28, 56, 70, 56, 28, 8, 1]
  | 9 => [1, 9, 36, 84, 126, 126, 84, 36, 9, 1]
  | 10 => [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1]
  | 11 => [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1]
  | 12 => [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1]
  | 13 => [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1]
  | 14 => [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1]
  | 15 => [1, 15, 105, 455, 1365, 3003, 5005, 6435, 6435, 5005, 3003, 1365, 455, 105, 15, 1]
  | 16 => [1, 16, 120, 560, 1820, 4368, 8008, 11440, 12870, 11440, 8008, 4368, 1820, 560, 120, 16, 1]
  | 17 => [1, 17, 136, 680, 2380, 6188, 12376, 19448, 24310, 24310, 19448, 12376, 6188, 2380, 680, 136, 17, 1]
  | 18 => [1, 18, 153, 816, 3060, 8568, 18564, 31824, 43758, 48620, 43758, 31824, 18564, 8568, 3060, 816, 153, 18, 1]
  | 19 => [1, 19, 171, 969, 3876, 11628, 27132, 50388, 75582, 92378, 92378, 75582, 50388, 27132, 11628, 3876, 969, 171, 19, 1]
  | 20 => [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 167960, 184756, 167960, 125970, 77520, 38760, 15504, 4845, 1140, 190, 20, 1]
  | 21 => [1, 21, 210, 1330, 5985, 20349, 54264, 116280, 203490, 293930, 352716, 352716, 293930, 203490, 116280, 54264, 20349, 5985, 1330, 210, 21, 1]
  | 22 => [1, 22, 231, 1540, 7315, 26334, 74613, 170544, 319770, 497420, 646646, 705432, 646646, 497420, 319770, 170544, 74613, 26334, 7315, 1540, 231, 22, 1]
  | 23 => [1, 23, 253, 1771, 8855, 33649, 100947, 245157, 490314, 817190, 1144066, 1352078, 1352078, 1144066, 817190, 490314, 245157, 100947, 33649, 8855, 1771, 253, 23, 1]
  | 24 => [1, 24, 276, 2024, 10626, 42504, 134596, 346104, 735471, 1307504, 1961256, 2496144, 2704156, 2496144, 1961256, 1307504, 735471, 346104, 134596, 42504, 10626, 2024, 276, 24, 1]
  | 25 => [1, 25, 300, 2300, 12650, 53130, 177100, 480700, 1081575, 2042975, 3268760, 4457400, 5200300, 5200300, 4457400, 3268760, 2042975, 1081575, 480700, 177100, 53130, 12650, 2300, 300, 25, 1]
  | 26 => [1, 26, 325, 2600, 14950, 65780, 230230, 657800, 1562275, 3124550, 5311735, 7726160, 9657700, 10400600, 9657700, 7726160, 5311735, 3124550, 1562275, 657800, 230230, 65780, 14950, 2600, 325, 26, 1]
  | 27 => [1, 27, 351, 2925, 17550, 80730, 296010, 888030, 2220075, 4686825, 8436285, 13037895, 17383860, 20058300, 20058300, 17383860, 13037895, 8436285, 4686825, 2220075, 888030, 296010, 80730, 17550, 2925, 351, 27, 1]
  | 28 => [1, 28, 378, 3276, 20475, 98280, 376740, 1184040, 3108105, 6906900, 13123110, 21474180, 30421755, 37442160, 40116600, 37442160, 30421755, 21474180, 13123110, 6906900, 3108105, 1184040, 376740, 98280, 20475, 3276, 378, 28, 1]
  | 29 => [1, 29, 406, 3654, 23751, 118755, 475020, 1560780, 4292145, 10015005, 20030010, 34597290, 51895935, 67863915, 77558760, 77558760, 67863915, 51895935, 34597290, 20030010, 10015005, 4292145, 1560780, 475020, 118755, 23751, 3654, 406, 29, 1]
  | _ => []

/-- Tabulated LIS coefficient rows `[s_{n, 1}, ..., s_{n, n}]` for `1 ≤ n ≤ 29`
(verified step-by-step against `lisPoly_recurrence` below). -/
def lisRowTable : ℕ → List ℤ
  | 1 => [1]
  | 2 => [1, 1]
  | 3 => [1, 4, 1]
  | 4 => [1, 11, 9, 1]
  | 5 => [1, 24, 44, 16, 1]
  | 6 => [1, 45, 148, 120, 25, 1]
  | 7 => [1, 76, 393, 568, 265, 36, 1]
  | 8 => [1, 119, 889, 2011, 1673, 511, 49, 1]
  | 9 => [1, 176, 1792, 5840, 7604, 4144, 896, 64, 1]
  | 10 => [1, 249, 3312, 14688, 27556, 23508, 9072, 1464, 81, 1]
  | 11 => [1, 340, 5721, 33120, 84580, 103984, 62820, 18096, 2265, 100, 1]
  | 12 => [1, 451, 9361, 68541, 228580, 382604, 333124, 150216, 33561, 3355, 121, 1]
  | 13 => [1, 584, 14652, 132352, 558481, 1221024, 1447536, 940720, 328977, 58696, 4796, 144, 1]
  | 14 => [1, 741, 22100, 241384, 1257113, 3478345, 5386704, 4766632, 2402257, 670813, 97812, 6656, 169, 1]
  | 15 => [1, 924, 32305, 419640, 2643641, 9029748, 17699017, 20459632, 14039753, 5649644, 1289145, 156520, 9009, 196, 1]
  | 16 => [1, 1135, 45969, 700375, 5249465, 21693399, 52494505, 76807259, 68853705, 37725415, 12404249, 2356575, 241969, 11935, 225, 1]
  | 17 => [1, 1376, 63904, 1128544, 9924720, 48804704, 142896544, 258130464, 292893764, 209642080, 93853344, 25691744, 4127344, 363104, 15520, 256, 1]
  | 18 => [1, 1649, 87040, 1763648, 17983824, 103778064, 361598976, 790375968, 1107237028, 1003127364, 586658304, 218652096, 50610768, 6965648, 530944, 19856, 289, 1]
  | 19 => [1, 1956, 116433, 2683008, 31399952, 210126528, 859230864, 2235072960, 3788736516, 4237878352, 3137068548, 1527375744, 481338000, 95446976, 11380752, 758880, 25041, 324, 1]
  | 20 => [1, 2299, 153273, 3985497, 53059856, 407574320, 1932806160, 5900512320, 11903484420, 16111167916, 14724540580, 9074200500, 3735611280, 1008509360, 173246864, 18069912, 1062993, 31179, 361, 1]
  | 21 => [1, 2680, 198892, 5795760, 87092105, 761101696, 4143185600, 14668954560, 34730333700, 55943108320, 61867326256, 47072454400, 24528045060, 8650198400, 2023065280, 303992096, 27970185, 1462392, 38380, 400, 1]
  | 22 => [1, 3101, 254772, 8268952, 139283585, 1374011961, 8509897536, 34586684960, 94970195460, 179536711060, 236294793296, 217550442816, 139956860260, 62473826660, 19086354240, 3904511856, 517545161, 42320277, 1979572, 46760, 441, 1]
  | 23 => [1, 3564, 322553, 11596024, 217600977, 2406413156, 16824709209, 77800581056, 245236875620, 537678895600, 830526759876, 910010017184, 708403288516, 390410679120, 150968178020, 40342865376, 7280033369, 857571308, 62733649, 2640792, 56441, 484, 1]
  | 24 => [1, 4071, 404041, 16009587, 332835921, 4100868743, 32143051241, 167792887229, 601771159396, 1514591740860, 2713306932996, 3489168437836, 3232534838724, 2155679257116, 1029162836900, 348098751176, 82054709081, 13158910351, 1386680097, 91284171, 3476473, 67551, 529, 1]
  | 25 => [1, 4624, 501216, 21790384, 499394676, 6817399824, 59536026976, 348423120544, 1410651562881, 4039625449024, 8307546504576, 12389941247424, 13471666051024, 10691756275776, 6176583836544, 2579300681056, 769552733569, 161207922576, 23126893024, 2193072816, 130605684, 4521616, 80224, 576, 1]
  | 26 => [1, 5225, 616240, 29274400, 736255300, 11080523700, 107216772400, 699110484920, 3173238322225, 10258433383825, 24003308612800, 41095726905600, 51823002584848, 48270432235600, 33186931435200, 16769478470800, 6177180692225, 1637842475545, 306924852400, 39622136800, 3399029700, 184006900, 5816240, 94600, 625, 1]
  | 27 => [1, 5876, 751465, 38860640, 1068117700, 17641598000, 188195124100, 1359685062320, 6876291177145, 24921751271300, 65830445448625, 128236442422400, 185637998370448, 200539309440448, 161814063366800, 97309465084000, 43373467279025, 14198400704020, 3367687397945, 567890111200, 66320442500, 5171623600, 255603140, 7405840, 110825, 676, 1]
  | 28 => [1, 6579, 909441, 51019605, 1526774340, 27560414700, 322665948900, 2570135920920, 14401963209465, 58157636745195, 172227306364425, 378743803065225, 623821711048848, 773611395630896, 723958521439248, 510955685533800, 271043107794225, 107362212765795, 31439558784465, 6710271645645, 1023641309700, 108665001900, 7736104740, 350466480, 9341865, 129051, 729, 1]
  | 29 => [1, 7336, 1092924, 66302496, 2152731945, 42310763040, 541401462000, 4732862191920, 29239167944385, 130828176821160, 431676390466620, 1064264300190000, 1978899415420473, 2792195822831744, 2999622072926144, 2455331583606048, 1528607070797625, 720600781066920, 255338925283260, 67284118863360, 12991228161345, 1801419156000, 174584832240, 11392464720, 474795945, 11682216, 149436, 784, 1]
  | _ => []

private lemma pascalRowTable_step :
    ∀ n ∈ List.range 29, pascalRowTable (n + 1) = nextPascalRow (pascalRowTable n) := by
  decide

private lemma lisRowTable_step :
    ∀ m ∈ List.range 28,
      lisRowTable (m + 2) =
        nextLisRow (m + 2) (lisRowTable (m + 1))
          (pascalRowTable m) (pascalRowTable (m + 1)) (pascalRowTable (m + 2)) := by
  decide

lemma pascalRowTable_getD (n : ℕ) (hn : n ≤ 29) (k : ℕ) :
    (pascalRowTable n).getD k 0 = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [pascalRowTable]
    | succ k' => simp [pascalRowTable]
  | succ n ih =>
    have hmem : n ∈ List.range 29 := by simp only [List.mem_range]; omega
    rw [pascalRowTable_step n hmem]
    cases k with
    | zero => simp [nextPascalRow]
    | succ k' =>
      simp only [nextPascalRow, List.getD_cons_succ, nextPascalRowAux_getD,
        ih (by omega), Nat.choose_succ_succ]

lemma lisRowTable_getD (n : ℕ) (hn1 : 1 ≤ n) (hn29 : n ≤ 29) (j : ℕ) :
    (lisRowTable n).getD j 0 = (skewMergedLisCount n (j + 1) : ℤ) := by
  induction n generalizing j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      cases j with
      | zero => simp [lisRowTable, skewMergedLisCount_self 1 (by omega)]
      | succ j' =>
        simp [lisRowTable, skewMergedLisCount_eq_zero_of_gt (show 1 < j' + 1 + 1 by omega)]
    | succ m' =>
      have hmem : m' ∈ List.range 28 := by simp only [List.mem_range]; omega
      rw [lisRowTable_step m' hmem, nextLisRow, getD_map_range]
      by_cases hj : j < m' + 2
      · rw [ite_eq_left hj]
        simp only [pascalRowTable_getD (m' + 2) (by omega),
          pascalRowTable_getD (m' + 1) (by omega),
          pascalRowTable_getD m' (by omega), sqZ]
        have hrec := congrArg (fun p : Polynomial ℤ => p.coeff (j + 1))
          (lisPoly_recurrence ℤ (m' + 2) (by omega))
        simp only [show m' + 2 - 1 = m' + 1 by omega, show m' + 2 - 2 = m' by omega,
          Polynomial.coeff_sub, Polynomial.coeff_add, add_mul, sub_mul, one_mul,
          Polynomial.coeff_X_mul, Polynomial.coeff_ofNat_mul,
          lisPoly_coeff_eq ℤ (show 1 ≤ m' + 2 by omega),
          lisPoly_coeff_eq ℤ (show 1 ≤ m' + 1 by omega),
          hookPoly_coeff] at hrec
        have hprev_j : (lisRowTable (m' + 1)).getD j 0 =
            (skewMergedLisCount (m' + 1) (j + 1) : ℤ) := ih (by omega) (by omega) j
        have hprev_jm1 :
            (if j = 0 then (0 : ℤ) else (lisRowTable (m' + 1)).getD (j - 1) 0) =
              (skewMergedLisCount (m' + 1) j : ℤ) := by
          cases j with
          | zero =>
            simp [skewMergedLisCount_eq_zero_of_zero (show 1 ≤ m' + 1 by omega)]
          | succ j' =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            exact ih (by omega) (by omega) j'
        rw [hprev_j, hprev_jm1]
        push_cast [sq] at hrec
        linarith
      · rw [ite_eq_right hj, skewMergedLisCount_eq_zero_of_gt (by omega : m' + 2 < j + 1),
          Nat.cast_zero]

private lemma lisRowTable_len_all :
    ∀ n ∈ List.range' 1 29, (lisRowTable n).length = n := by
  decide

lemma lisRowTable_length (n : ℕ) (hn1 : 1 ≤ n) (hn29 : n ≤ 29) :
    (lisRowTable n).length = n := by
  apply lisRowTable_len_all
  rw [List.mem_range'_1]
  omega

/-- Convert a list of integer coefficients `[c_0, c_1, ..., c_d]` to the polynomial
`∑ c_i X^i` in Horner form. -/
noncomputable def polyOfList (R : Type*) [CommRing R] : List ℤ → Polynomial R
  | [] => 0
  | c :: cs => Polynomial.C (c : R) + Polynomial.X * polyOfList R cs

lemma polyOfList_coeff (R : Type*) [CommRing R] (cs : List ℤ) (j : ℕ) :
    (polyOfList R cs).coeff j = ((cs.getD j 0 : ℤ) : R) := by
  induction cs generalizing j with
  | nil => simp [polyOfList]
  | cons c cs ih =>
    cases j with
    | zero => simp [polyOfList]
    | succ j' =>
      simp only [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, List.getD_cons_succ, ih]

lemma lisPoly_eq_X_mul_polyOfList (R : Type*) [CommRing R] (n : ℕ) (hn1 : 1 ≤ n) (hn29 : n ≤ 29) :
    lisPoly R n = Polynomial.X * polyOfList R (lisRowTable n) := by
  ext k
  rw [lisPoly_coeff_eq R hn1 k]
  cases k with
  | zero =>
    simp [skewMergedLisCount_eq_zero_of_zero hn1]
  | succ j =>
    rw [Polynomial.coeff_X_mul, polyOfList_coeff, lisRowTable_getD n hn1 hn29 j]
    simp

lemma lisPoly_eq_polyOfList_cons (R : Type*) [CommRing R] (n : ℕ) (hn1 : 1 ≤ n) (hn29 : n ≤ 29) :
    lisPoly R n = polyOfList R (0 :: lisRowTable n) := by
  rw [lisPoly_eq_X_mul_polyOfList R n hn1 hn29]
  simp [polyOfList]

/-! ## 2. Laguerre's Inequality for Real-Rooted Polynomials -/

/-- Laguerre's expression `P'(x)^2 - P(x) * P''(x)` for a real polynomial `P`. -/
noncomputable def laguerreExpr (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  (P.derivative.eval x) ^ 2 - P.eval x * P.derivative.derivative.eval x

lemma laguerreExpr_mul (f g : Polynomial ℝ) (x : ℝ) :
    laguerreExpr (f * g) x =
      laguerreExpr f x * (g.eval x) ^ 2 + (f.eval x) ^ 2 * laguerreExpr g x := by
  simp only [laguerreExpr, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.eval_mul, Polynomial.eval_add]
  ring

/-- **Laguerre's Inequality:** Every polynomial splitting over `ℝ` satisfies
`P'(x)^2 - P(x) * P''(x) ≥ 0` for all `x ∈ ℝ`. -/
theorem laguerreExpr_nonneg_of_splits {P : Polynomial ℝ} (hP : P.Splits) (x : ℝ) :
    0 ≤ laguerreExpr P x := by
  change P ∈ Submonoid.closure ({Polynomial.C a | a : ℝ} ∪ {Polynomial.X + Polynomial.C a | a : ℝ})
    at hP
  refine Submonoid.closure_induction (motive := fun f _ => 0 ≤ laguerreExpr f x)
    ?_ ?_ ?_ hP
  · intro f hf
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [laguerreExpr]
    · simp [laguerreExpr]
  · simp [laguerreExpr]
  · intro f g _ _ hf hg
    rw [laguerreExpr_mul]
    positivity

/-! ## 3. Exact Integer Derivatives & Tail-Recursive Homogeneous Horner Evaluation -/

/-- Auxiliary coefficient derivative starting at degree index `k`. -/
def derivListAux (k : ℕ) : List ℤ → List ℤ
  | [] => []
  | c :: cs => (k : ℤ) * c :: derivListAux (k + 1) cs

/-- Exact integer derivative of a coefficient list `[c_0, c_1, ...]`. -/
def derivList : List ℤ → List ℤ
  | [] => []
  | _ :: cs => derivListAux 1 cs

lemma derivListAux_length (k : ℕ) (cs : List ℤ) : (derivListAux k cs).length = cs.length := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih => simp [derivListAux, ih]

lemma derivListAux_getD (k : ℕ) (cs : List ℤ) (j : ℕ) :
    (derivListAux k cs).getD j 0 = ((k + j : ℕ) : ℤ) * cs.getD j 0 := by
  induction cs generalizing k j with
  | nil => simp [derivListAux]
  | cons c cs ih =>
    cases j with
    | zero => simp [derivListAux]
    | succ j' =>
      simp only [derivListAux, List.getD_cons_succ, ih]
      rw [show k + 1 + j' = k + (j' + 1) by omega]

lemma polyOfList_derivative (cs : List ℤ) :
    (polyOfList ℝ cs).derivative = polyOfList ℝ (derivList cs) := by
  ext j
  rw [Polynomial.coeff_derivative, polyOfList_coeff, polyOfList_coeff]
  cases cs with
  | nil => simp [derivList]
  | cons c cs' =>
    simp only [derivList, List.getD_cons_succ, derivListAux_getD]
    push_cast
    ring

/-- Tail-recursive accumulator for homogeneous integer evaluation:
`evalHomTail p d cs acc pp = acc * d^|cs| + pp * d^(|cs|-1) * P_cs(p/d)`. -/
def evalHomTail (p d : ℤ) : List ℤ → ℤ → ℤ → ℤ
  | [], acc, _ => acc
  | c :: cs, acc, pp => evalHomTail p d cs (acc * d + c * pp) (pp * p)

/-- Homogeneous integer evaluation `d^(cs.length - 1) * (polyOfList ℝ cs).eval (p / d)`. -/
def evalHom (cs : List ℤ) (p : ℤ) (d : ℕ) : ℤ :=
  match cs with
  | [] => 0
  | c :: rest => evalHomTail p (d : ℤ) rest c p

lemma evalHomTail_eq (p : ℤ) (d : ℕ) (hd : 0 < d) (cs : List ℤ) (acc pp : ℤ) :
    (evalHomTail p (d : ℤ) cs acc pp : ℝ) =
      (acc : ℝ) * (d : ℝ) ^ cs.length +
        (pp : ℝ) * (d : ℝ) ^ (cs.length - 1) * (polyOfList ℝ cs).eval ((p : ℝ) / (d : ℝ)) := by
  induction cs generalizing acc pp with
  | nil => simp [evalHomTail, polyOfList]
  | cons c rest ih =>
    rw [evalHomTail, ih]
    simp only [polyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, List.length_cons, Nat.add_sub_cancel]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    cases rest with
    | nil =>
      simp [polyOfList]
      ring
    | cons c' rest' =>
      have hlen : (c' :: rest').length = (c' :: rest').length - 1 + 1 := by simp
      push_cast
      have hpow1 : (d : ℝ) ^ ((c' :: rest').length + 1) =
          (d : ℝ) ^ (c' :: rest').length * (d : ℝ) := pow_succ _ _
      have hpow2 : (d : ℝ) ^ (c' :: rest').length =
          (d : ℝ) ^ ((c' :: rest').length - 1) * (d : ℝ) := by
        conv_lhs => rw [hlen, pow_succ]
      rw [hpow1, hpow2]
      field_simp [hd_ne]
      ring

lemma eval_polyOfList_rat (cs : List ℤ) (hcs : cs ≠ []) (p : ℤ) (d : ℕ) (hd : 0 < d) :
    (polyOfList ℝ cs).eval ((p : ℝ) / (d : ℝ)) * (d : ℝ) ^ (cs.length - 1) =
      (evalHom cs p d : ℝ) := by
  cases cs with
  | nil => exact (hcs rfl).elim
  | cons c rest =>
    unfold evalHom
    rw [evalHomTail_eq p d hd rest c p]
    simp only [polyOfList, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, List.length_cons, Nat.add_sub_cancel]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    cases rest with
    | nil => simp [polyOfList]
    | cons c' rest' =>
      have hlen : (c' :: rest').length = (c' :: rest').length - 1 + 1 := by simp
      have hpow : (d : ℝ) ^ (c' :: rest').length =
          (d : ℝ) ^ ((c' :: rest').length - 1) * (d : ℝ) := by
        conv_lhs => rw [hlen, pow_succ]
      rw [hpow]
      field_simp [hd_ne]

/-! ## 4. Failure of Real-Rootedness at `n = 29` via Laguerre Witness -/

/-- Integer scaled Laguerre numerator at `x = p / d` for `L_n` (`d^(2n - 2) * laguerreExpr L_n (p/d)`). -/
def laguerreNum (n : ℕ) (p : ℤ) (d : ℕ) : ℤ :=
  let l0 := 0 :: lisRowTable n
  let l1 := derivList l0
  let l2 := derivList l1
  (evalHom l1 p d) ^ 2 - evalHom l0 p d * evalHom l2 p d

lemma laguerreNum_29_neg : laguerreNum 29 (-1) 43 < 0 := by decide

/-- **Theorem 1.3 (Failure of real-rootedness at `n = 29`):**
The LIS generating polynomial `L_29(x)` does NOT split over `ℝ`. -/
theorem lisPoly_29_not_splits : ¬ (lisPoly ℝ 29).Splits := by
  intro hsplits
  have hnonneg := laguerreExpr_nonneg_of_splits hsplits ((-1 : ℝ) / (43 : ℝ))
  let l0 := 0 :: lisRowTable 29
  let l1 := derivList l0
  let l2 := derivList l1
  have hl0_len : l0.length = 30 := by simp [l0, lisRowTable_length 29 (by omega) (by omega)]
  have hl1_len : l1.length = 29 := by
    simp [l1, l0, derivList, derivListAux_length, lisRowTable_length 29 (by omega) (by omega)]
  have hl2_len : l2.length = 28 := by
    have hl1_cons : ∃ a t, l1 = a :: t := by
      cases h : l1 with
      | nil => simp [h] at hl1_len
      | cons a t => exact ⟨a, t, rfl⟩
    rcases hl1_cons with ⟨a, t, ht⟩
    have ht_len : t.length = 28 := by rw [ht] at hl1_len; simp at hl1_len; exact hl1_len
    simp [l2, ht, derivList, derivListAux_length, ht_len]
  have hl0_ne : l0 ≠ [] := by intro h; simp [h] at hl0_len
  have hl1_ne : l1 ≠ [] := by intro h; simp [h] at hl1_len
  have hl2_ne : l2 ≠ [] := by intro h; simp [h] at hl2_len
  have heq0 : lisPoly ℝ 29 = polyOfList ℝ l0 :=
    lisPoly_eq_polyOfList_cons ℝ 29 (by omega) (by omega)
  have heq1 : (lisPoly ℝ 29).derivative = polyOfList ℝ l1 := by
    rw [heq0, polyOfList_derivative]
  have heq2 : (lisPoly ℝ 29).derivative.derivative = polyOfList ℝ l2 := by
    rw [heq1, polyOfList_derivative]
  have hv0 := eval_polyOfList_rat l0 hl0_ne (-1) 43 (by omega)
  have hv1 := eval_polyOfList_rat l1 hl1_ne (-1) 43 (by omega)
  have hv2 := eval_polyOfList_rat l2 hl2_ne (-1) 43 (by omega)
  rw [hl0_len] at hv0
  rw [hl1_len] at hv1
  rw [hl2_len] at hv2
  simp only [show 30 - 1 = 29 by rfl, show 29 - 1 = 28 by rfl,
    show 28 - 1 = 27 by rfl, Int.cast_neg, Int.cast_one, Nat.cast_ofNat] at hv0 hv1 hv2
  have hscaled :
      laguerreExpr (lisPoly ℝ 29) ((-1 : ℝ) / (43 : ℝ)) * (43 : ℝ) ^ 56 =
        (laguerreNum 29 (-1) 43 : ℝ) := by
    unfold laguerreExpr laguerreNum
    rw [heq2, heq1, heq0]
    push_cast
    calc
      (((polyOfList ℝ l1).eval ((-1 : ℝ) / 43)) ^ 2 -
          (polyOfList ℝ l0).eval ((-1 : ℝ) / 43) *
            (polyOfList ℝ l2).eval ((-1 : ℝ) / 43)) * (43 : ℝ) ^ 56
        = ((polyOfList ℝ l1).eval ((-1 : ℝ) / 43) * (43 : ℝ) ^ 28) ^ 2 -
          ((polyOfList ℝ l0).eval ((-1 : ℝ) / 43) * (43 : ℝ) ^ 29) *
            ((polyOfList ℝ l2).eval ((-1 : ℝ) / 43) * (43 : ℝ) ^ 27) := by ring
      _ = (evalHom l1 (-1) 43 : ℝ) ^ 2 -
          (evalHom l0 (-1) 43 : ℝ) * (evalHom l2 (-1) 43 : ℝ) := by rw [hv0, hv1, hv2]
  have hpos : (0 : ℝ) < (43 : ℝ) ^ 56 := by positivity
  have hneg_r : (laguerreNum 29 (-1) 43 : ℝ) < 0 := by exact_mod_cast laguerreNum_29_neg
  have hprod_nonneg : 0 ≤ laguerreExpr (lisPoly ℝ 29) ((-1 : ℝ) / (43 : ℝ)) * (43 : ℝ) ^ 56 :=
    mul_nonneg hnonneg hpos.le
  linarith

/-! ## 5. IVT Sign-Alternation Root-Counting Framework -/

/-- Exact integer check that `pts` is a strictly increasing list of nonpositive rationals with
positive denominators on which `polyOfList ℝ cs` strictly alternates nonzero sign. -/
def checkPts (cs : List ℤ) : List (ℤ × ℕ) → Bool
  | [] => false
  | [(p, d)] => decide (0 < d ∧ p ≤ 0)
  | (p1, d1) :: (p2, d2) :: rest =>
    decide (0 < d1 ∧ p1 ≤ 0 ∧ p1 * (d2 : ℤ) < p2 * (d1 : ℤ) ∧
      evalHom cs p1 d1 * evalHom cs p2 d2 < 0) &&
      checkPts cs ((p2, d2) :: rest)

noncomputable def ratVal (pt : ℤ × ℕ) : ℝ := (pt.1 : ℝ) / (pt.2 : ℝ)

lemma exists_root_Ioo_of_mul_neg (Q : Polynomial ℝ) {a b : ℝ} (hab : a < b)
    (hneg : Q.eval a * Q.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, Q.IsRoot r := by
  have hcont : ContinuousOn (fun x => Q.eval x) (Set.Icc a b) := Q.continuous.continuousOn
  have ha0 : Q.eval a ≠ 0 := fun h => by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg
  have hb0 : Q.eval b ≠ 0 := fun h => by rw [h, mul_zero] at hneg; exact lt_irrefl 0 hneg
  rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
  · have hb_pos : 0 < Q.eval b := by nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (Q.eval a) (Q.eval b) := ⟨ha_neg.le, hb_pos.le⟩
    obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hab.le hcont h0mem
    have hra : a < r := lt_of_le_of_ne hr_icc.1 (fun h => by rw [← h] at hr_eq; exact ha0 hr_eq)
    have hrb : r < b := lt_of_le_of_ne hr_icc.2 (fun h => by rw [h] at hr_eq; exact hb0 hr_eq)
    exact ⟨r, ⟨hra, hrb⟩, hr_eq⟩
  · have hb_neg : Q.eval b < 0 := by nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (Q.eval b) (Q.eval a) := ⟨hb_neg.le, ha_pos.le⟩
    obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' hab.le hcont h0mem
    have hra : a < r := lt_of_le_of_ne hr_icc.1 (fun h => by rw [← h] at hr_eq; exact ha0 hr_eq)
    have hrb : r < b := lt_of_le_of_ne hr_icc.2 (fun h => by rw [h] at hr_eq; exact hb0 hr_eq)
    exact ⟨r, ⟨hra, hrb⟩, hr_eq⟩

lemma exists_neg_roots_of_checkPts (cs : List ℤ) (hcs : cs ≠ []) (pts : List (ℤ × ℕ))
    (hchk : checkPts cs pts = true) :
    ∃ S : Finset ℝ, S.card = pts.length - 1 ∧
      ∀ r ∈ S, (polyOfList ℝ cs).IsRoot r ∧
        (∀ pt, pts.head? = some pt → ratVal pt < r) ∧ r < 0 := by
  induction pts with
  | nil => simp [checkPts] at hchk
  | cons pt1 rest ih =>
    rcases pt1 with ⟨p1, d1⟩
    cases rest with
    | nil =>
      refine ⟨∅, by simp, fun r hr => by simp at hr⟩
    | cons pt2 rest' =>
      rcases pt2 with ⟨p2, d2⟩
      simp only [checkPts, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hd1, _, hlt, hsign⟩, hrest⟩
      obtain ⟨S', hS'_card, hS'_prop⟩ := ih hrest
      have hd2_p2 : 0 < d2 ∧ p2 ≤ 0 := by
        cases rest' with
        | nil =>
          simp only [checkPts, decide_eq_true_eq] at hrest
          exact hrest
        | cons pt3 rest'' =>
          rcases pt3 with ⟨p3, d3⟩
          simp only [checkPts, Bool.and_eq_true, decide_eq_true_eq] at hrest
          exact ⟨hrest.1.1, hrest.1.2.1⟩
      have hd1_pos : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1
      have hd2_pos : (0 : ℝ) < (d2 : ℝ) := by exact_mod_cast hd2_p2.1
      have hrat_lt : ratVal (p1, d1) < ratVal (p2, d2) := by
        unfold ratVal
        rw [div_lt_div_iff₀ hd1_pos hd2_pos]
        exact_mod_cast hlt
      have hrat2_le : ratVal (p2, d2) ≤ 0 := by
        unfold ratVal
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd2_p2.2) hd2_pos.le
      have hev1 := eval_polyOfList_rat cs hcs p1 d1 hd1
      have hev2 := eval_polyOfList_rat cs hcs p2 d2 hd2_p2.1
      have hmul_neg :
          (polyOfList ℝ cs).eval (ratVal (p1, d1)) *
            (polyOfList ℝ cs).eval (ratVal (p2, d2)) < 0 := by
        have hpow_pos : (0 : ℝ) < (d1 : ℝ) ^ (cs.length - 1) * (d2 : ℝ) ^ (cs.length - 1) := by
          positivity
        have hprod_eq :
            ((polyOfList ℝ cs).eval (ratVal (p1, d1)) *
              (polyOfList ℝ cs).eval (ratVal (p2, d2))) *
              ((d1 : ℝ) ^ (cs.length - 1) * (d2 : ℝ) ^ (cs.length - 1)) =
            ((evalHom cs p1 d1 * evalHom cs p2 d2 : ℤ) : ℝ) := by
          unfold ratVal
          push_cast
          calc
            ((polyOfList ℝ cs).eval ((p1 : ℝ) / (d1 : ℝ)) *
                (polyOfList ℝ cs).eval ((p2 : ℝ) / (d2 : ℝ))) *
                ((d1 : ℝ) ^ (cs.length - 1) * (d2 : ℝ) ^ (cs.length - 1))
              = ((polyOfList ℝ cs).eval ((p1 : ℝ) / (d1 : ℝ)) * (d1 : ℝ) ^ (cs.length - 1)) *
                ((polyOfList ℝ cs).eval ((p2 : ℝ) / (d2 : ℝ)) * (d2 : ℝ) ^ (cs.length - 1)) := by
                ring
            _ = (evalHom cs p1 d1 : ℝ) * (evalHom cs p2 d2 : ℝ) := by rw [hev1, hev2]
        have hneg_r : ((evalHom cs p1 d1 * evalHom cs p2 d2 : ℤ) : ℝ) < 0 := by
          exact_mod_cast hsign
        nlinarith
      obtain ⟨r0, ⟨hr0_gt, hr0_lt⟩, hr0_root⟩ :=
        exists_root_Ioo_of_mul_neg (polyOfList ℝ cs) hrat_lt hmul_neg
      have hr0_not_mem : r0 ∉ S' := by
        intro hmem
        have hgt := (hS'_prop r0 hmem).2.1 (p2, d2) rfl
        linarith
      refine ⟨insert r0 S', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hr0_not_mem, hS'_card]
        simp
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · refine ⟨hr0_root, fun pt hpt => ?_, lt_of_lt_of_le hr0_lt hrat2_le⟩
          simp only [List.head?_cons, Option.some.injEq] at hpt
          subst hpt
          exact hr0_gt
        · obtain ⟨hroot, hgt2, hlt0⟩ := hS'_prop r hr'
          refine ⟨hroot, fun pt hpt => ?_, hlt0⟩
          simp only [List.head?_cons, Option.some.injEq] at hpt
          subst hpt
          exact lt_trans hrat_lt (hgt2 (p2, d2) rfl)

lemma exists_distinct_real_roots_of_checkPts (n : ℕ) (hn1 : 1 ≤ n) (hn29 : n ≤ 29)
    (pts : List (ℤ × ℕ)) (hchk : checkPts (lisRowTable n) pts = true) :
    ∃ R : Finset ℝ, R.card = pts.length ∧
      (0 : ℝ) ∈ R ∧
      (∀ r ∈ R, (lisPoly ℝ n).IsRoot r ∧ r ≤ 0) := by
  have hcs_ne : lisRowTable n ≠ [] := by
    intro h; have := lisRowTable_length n hn1 hn29; rw [h] at this; simp at this; omega
  obtain ⟨S, hS_card, hS_prop⟩ := exists_neg_roots_of_checkPts (lisRowTable n) hcs_ne pts hchk
  have h0_not_mem : (0 : ℝ) ∉ S := fun h => lt_irrefl 0 (hS_prop 0 h).2.2
  have hpts_pos : 1 ≤ pts.length := by
    cases pts with
    | nil => simp [checkPts] at hchk
    | cons _ _ => simp
  refine ⟨insert 0 S, ?_, Finset.mem_insert_self 0 S, ?_⟩
  · rw [Finset.card_insert_of_notMem h0_not_mem, hS_card]; omega
  · intro r hr
    rw [lisPoly_eq_X_mul_polyOfList ℝ n hn1 hn29]
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact ⟨by simp [Polynomial.IsRoot], le_rfl⟩
    · obtain ⟨hroot, _, hneg⟩ := hS_prop r hr'
      exact ⟨by simp [Polynomial.IsRoot, hroot.eq_zero], hneg.le⟩

/-! ## 6. General Polynomial Root-Structure Lemmas over `ℝ` and `ℂ` -/

lemma finset_val_le_roots {P : Polynomial ℝ} (hP : P ≠ 0) {R : Finset ℝ}
    (hR : ∀ r ∈ R, P.IsRoot r) : R.val ≤ P.roots := by
  rw [Multiset.le_iff_count]
  intro r
  by_cases hr : r ∈ R
  · have hc1 : Multiset.count r R.val = 1 := Multiset.count_eq_one_of_mem R.nodup hr
    have hc2 : 0 < Multiset.count r P.roots := by
      rw [Multiset.count_pos, Polynomial.mem_roots hP]
      exact hR r hr
    omega
  · have hc0 : Multiset.count r R.val = 0 := by
      rw [Multiset.count_eq_zero]
      exact hr
    omega

lemma splits_and_squarefree_of_distinct_roots {P : Polynomial ℝ} (hP : P ≠ 0)
    {R : Finset ℝ} (hcard : R.card = P.natDegree) (hR : ∀ r ∈ R, P.IsRoot r) :
    P.Splits ∧ Squarefree P ∧ P.roots.Nodup ∧ P.roots.toFinset.card = P.natDegree := by
  have hle : R.val ≤ P.roots := finset_val_le_roots hP hR
  have hcard_le : P.roots.card ≤ R.val.card := by
    calc P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
      _ = R.val.card := hcard.symm
  have hroots_eq : P.roots = R.val :=
    (Multiset.eq_of_le_of_card_le hle hcard_le).symm
  have hsplits : P.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots_eq]
    exact hcard
  have hnodup : P.roots.Nodup := by
    rw [hroots_eq]; exact R.nodup
  have hsep : P.Separable := (Polynomial.nodup_roots_iff_of_splits hP hsplits).mp hnodup
  have hsq : Squarefree P := hsep.squarefree
  have htoFin : P.roots.toFinset.card = P.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hroots_eq]
    exact hcard
  exact ⟨hsplits, hsq, hnodup, htoFin⟩

lemma prod_X_sub_C_dvd_of_distinct_roots {P : Polynomial ℝ} {R : Finset ℝ}
    (hR : ∀ r ∈ R, P.IsRoot r) :
    (∏ r ∈ R, (Polynomial.X - Polynomial.C r)) ∣ P := by
  classical
  induction R using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hs : ∀ r ∈ s, P.IsRoot r := fun r hr => hR r (Finset.mem_insert_of_mem hr)
    obtain ⟨Q, hQ⟩ := ih hs
    have ha_root : P.IsRoot a := hR a (Finset.mem_insert_self a s)
    have hprod_ne : (∏ r ∈ s, (Polynomial.X - Polynomial.C r)).eval a ≠ 0 := by
      rw [Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro r hr
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
      exact fun heq => ha (heq ▸ hr)
    have hQa : Q.IsRoot a := by
      rw [Polynomial.IsRoot]
      have h0 : P.eval a = 0 := ha_root
      rw [hQ, Polynomial.eval_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']
    ring

/-- If a monic real polynomial `P` of degree `d + 2` does not split over `ℝ` yet has `d` distinct
real roots `R`, then `P` is squarefree, has exact `d` real roots (all simple), and has exact one
non-real complex-conjugate root pair `{z, conj z}`. -/
lemma degree_sub_two_real_roots_structure {P : Polynomial ℝ} (hmonic : P.Monic)
    (hnotsplits : ¬ P.Splits) {R : Finset ℝ} (hcard : R.card + 2 = P.natDegree)
    (hR : ∀ r ∈ R, P.IsRoot r) :
    Squarefree P ∧
    P.roots.Nodup ∧
    P.roots.card = R.card ∧
    P.roots.toFinset.card = R.card ∧
    ∃ z : ℂ, Polynomial.aeval z P = 0 ∧ z.im ≠ 0 ∧
      (P.map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ => w.im ≠ 0) =
        z ::ₘ {starRingEnd ℂ z} := by
  let F : Polynomial ℝ := ∏ r ∈ R, (Polynomial.X - Polynomial.C r)
  have hF_monic : F.Monic :=
    Polynomial.monic_prod_of_monic R _ (fun r _ => Polynomial.monic_X_sub_C r)
  have hF_deg : F.natDegree = R.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ => Polynomial.monic_X_sub_C r)]
    simp
  have hF_splits : F.Splits := by
    have hF_eq : F = (R.val.map fun r => Polynomial.X - Polynomial.C r).prod := rfl
    rw [hF_eq]
    apply Polynomial.Splits.multisetProd
    intro f hf
    rcases Multiset.mem_map.mp hf with ⟨r, _, rfl⟩
    exact Polynomial.Splits.X_sub_C r
  obtain ⟨G, hPG⟩ := prod_X_sub_C_dvd_of_distinct_roots hR
  have hG_ne : G ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPG; exact hmonic.ne_zero hPG
  have hG_deg : G.natDegree = 2 := by
    have hdeg := Polynomial.natDegree_mul hF_monic.ne_zero hG_ne
    rw [← hPG, hF_deg] at hdeg
    omega
  have hG_monic : G.Monic := by
    have hlc : P.leadingCoeff = F.leadingCoeff * G.leadingCoeff := by
      rw [hPG, Polynomial.leadingCoeff_mul]
    rw [hmonic.leadingCoeff, hF_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  -- G cannot have any real root, otherwise G splits over ℝ and hence P = F * G splits over ℝ
  have hG_no_real_root : ∀ x : ℝ, ¬ G.IsRoot x := by
    intro x hx
    obtain ⟨H, hGH⟩ := Polynomial.dvd_iff_isRoot.mpr hx
    have hH_ne : H ≠ 0 := by intro h0; rw [h0, mul_zero] at hGH; exact hG_ne hGH
    have hH_deg : H.natDegree = 1 := by
      have hdeg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hH_ne
      rw [← hGH, hG_deg, Polynomial.natDegree_X_sub_C] at hdeg
      omega
    have hH_monic : H.Monic := by
      have hlc : G.leadingCoeff = (Polynomial.X - Polynomial.C x).leadingCoeff * H.leadingCoeff := by
        rw [hGH, Polynomial.leadingCoeff_mul]
      rw [hG_monic.leadingCoeff, (Polynomial.monic_X_sub_C x).leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hH_splits : H.Splits :=
      Polynomial.Splits.of_natDegree_le_one_of_monic (by omega) hH_monic
    have hG_splits : G.Splits := by
      rw [hGH]; exact (Polynomial.Splits.X_sub_C x).mul hH_splits
    exact hnotsplits (by rw [hPG]; exact hF_splits.mul hG_splits)
  have hG_roots : G.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    exact hG_no_real_root x ((Polynomial.mem_roots hG_ne).mp hx)
  have hF_roots : F.roots = R.val := by
    have hle : R.val ≤ F.roots := finset_val_le_roots hF_monic.ne_zero (fun r hr => by
      simp only [Polynomial.IsRoot, F, Polynomial.eval_prod]
      exact Finset.prod_eq_zero hr (by simp))
    have hle2 : F.roots.card ≤ R.val.card := by
      calc F.roots.card ≤ F.natDegree := Polynomial.card_roots' F
        _ = R.val.card := hF_deg
    exact (Multiset.eq_of_le_of_card_le hle hle2).symm
  have hP_roots : P.roots = R.val := by
    rw [hPG, Polynomial.roots_mul (mul_ne_zero hF_monic.ne_zero hG_ne), hF_roots, hG_roots, add_zero]
  -- Inspect the complex roots of G
  have hinj : Function.Injective (algebraMap ℝ ℂ) := RingHom.injective (algebraMap ℝ ℂ)
  let GC : Polynomial ℂ := G.map (algebraMap ℝ ℂ)
  have hGC_monic : GC.Monic := hG_monic.map (algebraMap ℝ ℂ)
  have hGC_deg : GC.natDegree = 2 := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj G, hG_deg]
  have hGC_deg_pos : 0 < GC.degree := by
    rw [Polynomial.degree_eq_natDegree hGC_monic.ne_zero, hGC_deg]; decide
  obtain ⟨z, hz_root⟩ := Complex.exists_root hGC_deg_pos
  have hz_aeval_G : Polynomial.aeval z G = 0 := by
    simpa [GC, Polynomial.aeval_def, Polynomial.eval_map, Polynomial.IsRoot] using hz_root
  have hz_im_ne : z.im ≠ 0 := by
    intro him
    have hz_eq : z = algebraMap ℝ ℂ z.re := Complex.ext rfl (by simp [him])
    rw [hz_eq, Polynomial.aeval_algebraMap_apply] at hz_aeval_G
    exact hG_no_real_root z.re ((map_eq_zero_iff (algebraMap ℝ ℂ) hinj).mp hz_aeval_G)
  have hconj_ne : starRingEnd ℂ z ≠ z := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him
    exact hz_im_ne (by linarith)
  have hconj_root : GC.IsRoot (starRingEnd ℂ z) := by
    have h1 : (starRingEnd ℂ) (GC.eval z) = 0 := by rw [hz_root.eq_zero, map_zero]
    have hre : ∀ r : ℝ, (starRingEnd ℂ) (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ r :=
      fun r => Complex.conj_ofReal r
    have h2 : (starRingEnd ℂ) (GC.eval z) = GC.eval (starRingEnd ℂ z) := by
      simp only [GC, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, map_sum, map_mul,
        map_pow, hre]
    rw [Polynomial.IsRoot, ← h2, h1]
  have hpair_nodup : (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ).Nodup := by
    rw [Multiset.nodup_cons]
    exact ⟨by simp [hconj_ne.symm], Multiset.nodup_singleton _⟩
  have hGC_roots_eq : GC.roots = z ::ₘ {starRingEnd ℂ z} := by
    have hle : (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ) ≤ GC.roots := by
      rw [Multiset.le_iff_count]
      intro w
      by_cases hw : w ∈ (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ)
      · have hc1 : Multiset.count w (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ) = 1 :=
          Multiset.count_eq_one_of_mem hpair_nodup hw
        have hw_root : GC.IsRoot w := by
          simp only [Multiset.mem_cons, Multiset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact hz_root
          · exact hconj_root
        have hc2 : 0 < Multiset.count w GC.roots := by
          rw [Multiset.count_pos, Polynomial.mem_roots hGC_monic.ne_zero]
          exact hw_root
        omega
      · rw [Multiset.count_eq_zero.mpr hw]; exact Nat.zero_le _
    have hcard_le : GC.roots.card ≤ (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ).card := by
      calc GC.roots.card ≤ GC.natDegree := Polynomial.card_roots' GC
        _ = 2 := hGC_deg
        _ = (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ).card := rfl
    exact (Multiset.eq_of_le_of_card_le hle hcard_le).symm
  -- Complex roots of P = F * G
  let FC : Polynomial ℂ := F.map (algebraMap ℝ ℂ)
  let PC : Polynomial ℂ := P.map (algebraMap ℝ ℂ)
  have hPC_eq : PC = FC * GC := by
    dsimp only [PC, FC, GC]
    rw [hPG, Polynomial.map_mul]
  have hFC_monic : FC.Monic := hF_monic.map (algebraMap ℝ ℂ)
  have hFC_roots : FC.roots = R.val.map (algebraMap ℝ ℂ) := by
    have hFC_prod : FC = ∏ r ∈ R, (Polynomial.X - Polynomial.C (algebraMap ℝ ℂ r)) := by
      simp [FC, F, Polynomial.map_prod]
    have hle : R.val.map (algebraMap ℝ ℂ) ≤ FC.roots := by
      have hnodup_map : (R.val.map (algebraMap ℝ ℂ)).Nodup := R.nodup.map hinj
      rw [Multiset.le_iff_count]
      intro w
      by_cases hw : w ∈ R.val.map (algebraMap ℝ ℂ)
      · rw [Multiset.count_eq_one_of_mem hnodup_map hw]
        rcases Multiset.mem_map.mp hw with ⟨r, hr, rfl⟩
        have hroot : FC.IsRoot (algebraMap ℝ ℂ r) := by
          rw [Polynomial.IsRoot, hFC_prod, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hr (by simp)
        exact Nat.succ_le_of_lt
          (Multiset.count_pos.mpr ((Polynomial.mem_roots hFC_monic.ne_zero).mpr hroot))
      · rw [Multiset.count_eq_zero.mpr hw]; exact Nat.zero_le _
    have hle2 : FC.roots.card ≤ (R.val.map (algebraMap ℝ ℂ)).card := by
      calc FC.roots.card ≤ FC.natDegree := Polynomial.card_roots' FC
        _ = F.natDegree := Polynomial.natDegree_map_eq_of_injective hinj F
        _ = R.card := hF_deg
        _ = (R.val.map (algebraMap ℝ ℂ)).card := by simp
    exact (Multiset.eq_of_le_of_card_le hle hle2).symm
  have hPC_roots : PC.roots = R.val.map (algebraMap ℝ ℂ) + (z ::ₘ {starRingEnd ℂ z}) := by
    rw [hPC_eq, Polynomial.roots_mul (mul_ne_zero hFC_monic.ne_zero hGC_monic.ne_zero),
      hFC_roots, hGC_roots_eq]
  have hPC_nodup : PC.roots.Nodup := by
    rw [hPC_roots, Multiset.nodup_add]
    refine ⟨R.nodup.map hinj, hpair_nodup, Multiset.disjoint_left.mpr fun {w} hw1 hw2 => ?_⟩
    rcases Multiset.mem_map.mp hw1 with ⟨r, _, rfl⟩
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hw2
    rcases hw2 with h | h
    · have := congrArg Complex.im h
      simp at this
      exact hz_im_ne this.symm
    · have := congrArg Complex.im h
      simp at this
      exact hz_im_ne this
  have hPC_splits : PC.Splits := IsAlgClosed.splits PC
  have hPC_sep : PC.Separable :=
    (Polynomial.nodup_roots_iff_of_splits (hmonic.map (algebraMap ℝ ℂ)).ne_zero hPC_splits).mp
      hPC_nodup
  have hP_sep : P.Separable := (Polynomial.separable_map (algebraMap ℝ ℂ)).mp hPC_sep
  have hP_sq : Squarefree P := hP_sep.squarefree
  have hz_aeval_P : Polynomial.aeval z P = 0 := by
    rw [hPG, map_mul, hz_aeval_G, mul_zero]
  have hfilter : PC.roots.filter (fun w : ℂ => w.im ≠ 0) = z ::ₘ {starRingEnd ℂ z} := by
    rw [hPC_roots, Multiset.filter_add]
    have h1 : (R.val.map (algebraMap ℝ ℂ)).filter (fun w : ℂ => w.im ≠ 0) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro w hw
      rcases Multiset.mem_map.mp hw with ⟨r, _, rfl⟩
      simp
    have h2 : (z ::ₘ {starRingEnd ℂ z} : Multiset ℂ).filter (fun w : ℂ => w.im ≠ 0) =
        z ::ₘ {starRingEnd ℂ z} := by
      rw [Multiset.filter_eq_self]
      intro w hw
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hz_im_ne
      · simp only [Complex.conj_im, neg_ne_zero]; exact hz_im_ne
    rw [h1, h2, zero_add]
  refine ⟨hP_sq, ?_, ?_, ?_, z, hz_aeval_P, hz_im_ne, hfilter⟩
  · rw [hP_roots]; exact R.nodup
  · rw [hP_roots]; rfl
  · rw [hP_roots, Multiset.toFinset_card_of_nodup R.nodup]; rfl

/-! ## 7. Kernel-Verified Witness Table for `1 ≤ n ≤ 29` and Theorem 1.3 -/

/-- Exact rational sign-alternation sample points for `Q_n(x) = L_n(x) / x` (`1 ≤ n ≤ 29`,
overall maximum denominator `43`). -/
def witnessPts : ℕ → List (ℤ × ℕ)
  | 1 => [(0, 1)]
  | 2 => [(-2, 1), (0, 1)]
  | 3 => [(-5, 1), (-2, 1), (0, 1)]
  | 4 => [(-9, 1), (-4, 1), (-1, 1), (0, 1)]
  | 5 => [(-14, 1), (-8, 1), (-2, 1), (-1, 2), (0, 1)]
  | 6 => [(-21, 1), (-12, 1), (-3, 1), (-1, 1), (-1, 3), (0, 1)]
  | 7 => [(-28, 1), (-16, 1), (-4, 1), (-1, 1), (-1, 2), (-1, 4), (0, 1)]
  | 8 => [(-38, 1), (-22, 1), (-5, 1), (-2, 1), (-1, 1), (-1, 2), (-1, 5), (0, 1)]
  | 9 => [(-48, 1), (-29, 1), (-7, 1), (-3, 1), (-1, 1), (-1, 2), (-1, 3), (-1, 6), (0, 1)]
  | 10 => [(-60, 1), (-36, 1), (-9, 1), (-3, 1), (-2, 1), (-1, 1), (-1, 2), (-1, 4), (-1, 8), (0, 1)]
  | 11 => [(-73, 1), (-44, 1), (-11, 1), (-4, 1), (-2, 1), (-1, 1), (-1, 2), (-1, 3), (-1, 5), (-1, 9), (0, 1)]
  | 12 => [(-88, 1), (-53, 1), (-13, 1), (-5, 1), (-3, 1), (-3, 2), (-1, 1), (-1, 2), (-1, 3), (-1, 6), (-1, 11), (0, 1)]
  | 13 => [(-104, 1), (-63, 1), (-16, 1), (-6, 1), (-3, 1), (-2, 1), (-1, 1), (-2, 3), (-1, 2), (-1, 4), (-1, 7), (-1, 12), (0, 1)]
  | 14 => [(-121, 1), (-74, 1), (-18, 1), (-7, 1), (-4, 1), (-2, 1), (-3, 2), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 8), (-1, 14), (0, 1)]
  | 15 => [(-140, 1), (-85, 1), (-21, 1), (-8, 1), (-5, 1), (-3, 1), (-2, 1), (-1, 1), (-2, 3), (-1, 2), (-1, 3), (-1, 5), (-1, 9), (-1, 16), (0, 1)]
  | 16 => [(-160, 1), (-97, 1), (-24, 1), (-10, 1), (-5, 1), (-3, 1), (-2, 1), (-3, 2), (-1, 1), (-1, 2), (-1, 3), (-1, 4), (-1, 6), (-1, 10), (-1, 18), (0, 1)]
  | 17 => [(-182, 1), (-110, 1), (-27, 1), (-11, 1), (-6, 1), (-4, 1), (-2, 1), (-3, 2), (-1, 1), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 6), (-1, 12), (-1, 20), (0, 1)]
  | 18 => [(-205, 1), (-124, 1), (-31, 1), (-12, 1), (-7, 1), (-4, 1), (-3, 1), (-2, 1), (-3, 2), (-1, 1), (-2, 3), (-1, 2), (-1, 3), (-1, 5), (-1, 7), (-1, 13), (-1, 22), (0, 1)]
  | 19 => [(-229, 1), (-139, 1), (-34, 1), (-14, 1), (-8, 1), (-5, 1), (-3, 1), (-2, 1), (-3, 2), (-1, 1), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 8), (-1, 15), (-1, 24), (0, 1)]
  | 20 => [(-255, 1), (-155, 1), (-38, 1), (-15, 1), (-9, 1), (-5, 1), (-4, 1), (-5, 2), (-2, 1), (-4, 3), (-1, 1), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 6), (-1, 9), (-1, 17), (-1, 26), (0, 1)]
  | 21 => [(-282, 1), (-171, 1), (-42, 1), (-17, 1), (-10, 1), (-6, 1), (-4, 1), (-3, 1), (-2, 1), (-3, 2), (-1, 1), (-3, 4), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 6), (-1, 10), (-1, 19), (-1, 29), (0, 1)]
  | 22 => [(-311, 1), (-188, 1), (-46, 1), (-19, 1), (-11, 1), (-7, 1), (-4, 1), (-3, 1), (-2, 1), (-3, 2), (-4, 3), (-1, 1), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 7), (-1, 11), (-1, 21), (-1, 31), (0, 1)]
  | 23 => [(-340, 1), (-206, 1), (-50, 1), (-21, 1), (-12, 1), (-7, 1), (-5, 1), (-3, 1), (-5, 2), (-2, 1), (-3, 2), (-1, 1), (-3, 4), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 8), (-1, 12), (-1, 23), (-1, 33), (0, 1)]
  | 24 => [(-372, 1), (-225, 1), (-55, 1), (-23, 1), (-13, 1), (-8, 1), (-5, 1), (-4, 1), (-3, 1), (-2, 1), (-3, 2), (-4, 3), (-1, 1), (-2, 3), (-1, 2), (-2, 5), (-1, 3), (-1, 4), (-1, 6), (-1, 8), (-1, 13), (-1, 26), (-1, 35), (0, 1)]
  | 25 => [(-404, 1), (-245, 1), (-59, 1), (-25, 1), (-14, 1), (-9, 1), (-6, 1), (-4, 1), (-3, 1), (-5, 2), (-2, 1), (-3, 2), (-1, 1), (-3, 4), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 9), (-1, 14), (-1, 29), (-1, 38), (0, 1)]
  | 26 => [(-438, 1), (-265, 1), (-64, 1), (-27, 1), (-15, 1), (-10, 1), (-6, 1), (-5, 1), (-3, 1), (-5, 2), (-2, 1), (-3, 2), (-4, 3), (-1, 1), (-2, 3), (-3, 5), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 7), (-1, 10), (-1, 15), (-1, 32), (-1, 40), (0, 1)]
  | 27 => [(-474, 1), (-287, 1), (-69, 1), (-29, 1), (-16, 1), (-10, 1), (-7, 1), (-5, 1), (-4, 1), (-3, 1), (-2, 1), (-5, 3), (-3, 2), (-1, 1), (-3, 4), (-2, 3), (-1, 2), (-2, 5), (-1, 3), (-1, 4), (-1, 5), (-1, 7), (-1, 11), (-1, 16), (-1, 35), (-1, 42), (0, 1)]
  | 28 => [(-510, 1), (-309, 1), (-74, 1), (-31, 1), (-18, 1), (-11, 1), (-8, 1), (-5, 1), (-4, 1), (-3, 1), (-5, 2), (-2, 1), (-3, 2), (-5, 4), (-1, 1), (-3, 4), (-2, 3), (-1, 2), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 8), (-1, 12), (-1, 17), (-1, 39), (-1, 43), (0, 1)]
  | 29 => [(-549, 1), (-332, 1), (-80, 1), (-33, 1), (-19, 1), (-12, 1), (-8, 1), (-6, 1), (-4, 1), (-3, 1), (-5, 2), (-2, 1), (-3, 2), (-4, 3), (-1, 1), (-4, 5), (-2, 3), (-1, 2), (-2, 5), (-1, 3), (-1, 4), (-1, 5), (-1, 6), (-1, 9), (-1, 12), (-1, 18), (0, 1)]
  | _ => []

private lemma checkPts_1_12 :
    ∀ n ∈ List.range' 1 12,
      checkPts (lisRowTable n) (witnessPts n) = true ∧ (witnessPts n).length = n := by
  decide

private lemma checkPts_13_20 :
    ∀ n ∈ List.range' 13 8,
      checkPts (lisRowTable n) (witnessPts n) = true ∧ (witnessPts n).length = n := by
  decide

private lemma checkPts_21_24 :
    ∀ n ∈ List.range' 21 4,
      checkPts (lisRowTable n) (witnessPts n) = true ∧ (witnessPts n).length = n := by
  decide

private lemma checkPts_25_26 :
    ∀ n ∈ List.range' 25 2,
      checkPts (lisRowTable n) (witnessPts n) = true ∧ (witnessPts n).length = n := by
  decide

private lemma checkPts_27 :
    checkPts (lisRowTable 27) (witnessPts 27) = true ∧ (witnessPts 27).length = 27 := by
  decide

private lemma checkPts_28 :
    checkPts (lisRowTable 28) (witnessPts 28) = true ∧ (witnessPts 28).length = 28 := by
  decide

lemma checkPts_range_1_to_28 (n : ℕ) (hn1 : 1 ≤ n) (hn28 : n ≤ 28) :
    checkPts (lisRowTable n) (witnessPts n) = true ∧ (witnessPts n).length = n := by
  by_cases h1 : n ≤ 12
  · exact checkPts_1_12 n (by rw [List.mem_range'_1]; omega)
  · by_cases h2 : n ≤ 20
    · exact checkPts_13_20 n (by rw [List.mem_range'_1]; omega)
    · by_cases h3 : n ≤ 24
      · exact checkPts_21_24 n (by rw [List.mem_range'_1]; omega)
      · by_cases h4 : n ≤ 26
        · exact checkPts_25_26 n (by rw [List.mem_range'_1]; omega)
        · by_cases h5 : n = 27
          · subst h5; exact checkPts_27
          · have h6 : n = 28 := by omega
            subst h6; exact checkPts_28

lemma checkPts_29 :
    checkPts (lisRowTable 29) (witnessPts 29) = true ∧ (witnessPts 29).length = 27 := by
  decide

/-- **Theorem 1.3 (Part A, real-rootedness for `1 ≤ n ≤ 28`):**
For every `1 ≤ n ≤ 28`, the LIS polynomial `L_n(x) = lisPoly ℝ n` splits completely over `ℝ`,
is squarefree, and has exact `n` distinct real roots (`0` and `n - 1` strictly negative). -/
theorem lisPoly_real_rooted_le_28 (n : ℕ) (hn1 : 1 ≤ n) (hn28 : n ≤ 28) :
    (lisPoly ℝ n).Splits ∧
    Squarefree (lisPoly ℝ n) ∧
    (lisPoly ℝ n).roots.Nodup ∧
    (lisPoly ℝ n).roots.toFinset.card = n := by
  obtain ⟨hchk, hlen⟩ := checkPts_range_1_to_28 n hn1 hn28
  obtain ⟨R, hRcard, _, hRprop⟩ :=
    exists_distinct_real_roots_of_checkPts n hn1 (by omega) (witnessPts n) hchk
  obtain ⟨hdeg, hmonic⟩ := lisPoly_natDegree_and_monic n hn1
  have hcard : R.card = (lisPoly ℝ n).natDegree := by omega
  obtain ⟨hsplits, hsq, hnodup, htoFin⟩ :=
    splits_and_squarefree_of_distinct_roots hmonic.ne_zero hcard (fun r hr => (hRprop r hr).1)
  rw [hdeg] at htoFin
  exact ⟨hsplits, hsq, hnodup, htoFin⟩

/-- **Theorem 1.3 (Part B, exact failure and root structure at `n = 29`):**
At `n = 29`, `L_29(x)` does NOT split over `ℝ`, is squarefree, has exact `27` distinct real roots
(all simple), and has exact `1` non-real complex-conjugate root pair `{z, conj z}`. -/
theorem lisPoly_29_root_structure :
    ¬ (lisPoly ℝ 29).Splits ∧
    Squarefree (lisPoly ℝ 29) ∧
    (lisPoly ℝ 29).roots.Nodup ∧
    (lisPoly ℝ 29).roots.card = 27 ∧
    (lisPoly ℝ 29).roots.toFinset.card = 27 ∧
    ∃ z : ℂ, Polynomial.aeval z (lisPoly ℝ 29) = 0 ∧ z.im ≠ 0 ∧
      ((lisPoly ℝ 29).map (algebraMap ℝ ℂ)).roots.filter (fun w : ℂ => w.im ≠ 0) =
        z ::ₘ {starRingEnd ℂ z} := by
  obtain ⟨hchk, hlen⟩ := checkPts_29
  obtain ⟨R, hRcard, _, hRprop⟩ :=
    exists_distinct_real_roots_of_checkPts 29 (by omega) (by omega) (witnessPts 29) hchk
  obtain ⟨hdeg, hmonic⟩ := lisPoly_natDegree_and_monic 29 (by omega)
  have hcard2 : R.card + 2 = (lisPoly ℝ 29).natDegree := by omega
  obtain ⟨hsq, hnodup, hrcard, htoFin, z, hza, hzim, hfilt⟩ :=
    degree_sub_two_real_roots_structure hmonic lisPoly_29_not_splits hcard2
      (fun r hr => (hRprop r hr).1)
  rw [hRcard, hlen] at hrcard htoFin
  exact ⟨lisPoly_29_not_splits, hsq, hnodup, hrcard, htoFin, z, hza, hzim, hfilt⟩

end SkewMergedLIS
