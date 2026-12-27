module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.NhdsWithin

/-!
# Exact Braid-Fusion Positivity Cone and TASEP Limit for the Multi-State ASEP

Statements of the main results from [the manuscript](https://doi.org/10.5281/zenodo.25065010),
resolving Conjectures 1 and 2 of Chihiro Matsui (*Multi-state asymmetric simple exclusion
processes*, *J. Stat. Phys.* 158(1), 158-191, 2015) for every spin parameter `l ≥ 1` and
every real asymmetry parameter `q > 0`.
-/

@[expose] public section

set_option warn.sorry false

namespace MatsuiMultistateASEP

open Finset Matrix Asymptotics Filter Topology

/-- Singularity-free symmetric `q`-integer `[n]_q` for `n : ℕ` and `q : ℝ`. -/
noncomputable def qIntNat (q : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, q ^ (2 * (j : ℤ) + 1 - (n : ℤ))

/-- Symmetric `q`-factorial `[n]_q! = ∏_{j=1}^n [j]_q`. -/
noncomputable def qFact (q : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, qIntNat q j

/-- Symmetric `q`-binomial coefficient `[n; k]_q`, defined to be `0` when `k > n`. -/
noncomputable def qBinom (q : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then qFact q n / (qFact q k * qFact q (n - k)) else 0

/-- Sign-rectified boundary linear functional `L_{s, i}(c; u)`. -/
noncomputable def L_si (l : ℕ) (s i : ℕ) (c : Fin l → ℝ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    (-1 : ℝ) ^ k * u ^ (-(((l - s + 1) * k : ℕ) : ℤ)) * qBinom u s k *
      (if h : i + k < l then c ⟨i + k, h⟩ else 0)

/-- Top-row facet functional `L_{l - 1 - i, i}(c; u)` for 0-based `i : Fin l`. -/
noncomputable def L_top (l : ℕ) (i : Fin l) (c : Fin l → ℝ) (u : ℝ) : ℝ :=
  L_si l (l - 1 - i.val) i.val c u

/-- Extreme ray vector `c^{(m)}(u) ∈ ℝ^l` for 0-based `m : Fin l`. -/
noncomputable def extremeRay (l : ℕ) (u : ℝ) (m : Fin l) : Fin l → ℝ :=
  fun i =>
    if i.val ≤ m.val then
      u ^ (-(((m.val + 1) * (m.val - i.val) : ℕ) : ℤ)) * qBinom u (l - 1 - i.val) (m.val - i.val)
    else 0

/-- Computational basis of `M` spin-1/2 qubits: bitstrings `Fin M → Bool`. -/
abbrev SpinBasis (M : ℕ) := Fin M → Bool

/-- Two-qubit Temperley-Lieb singlet vector `|ψ⟩ = q^{-1/2}|01⟩ - q^{1/2}|10⟩`. -/
noncomputable def psiVec (q : ℝ) : Bool → Bool → ℝ
  | false, true => (Real.sqrt q)⁻¹
  | true, false => -Real.sqrt q
  | _, _ => 0

/-- General two-site operator acting via kernel `K` on slots `(a, b)` and identity elsewhere. -/
def twoSiteOp (M : ℕ) (a b : Fin M) (_hab : a ≠ b) (K : Bool → Bool → Bool → Bool → ℝ) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  Matrix.of fun w' w =>
    if ∀ k : Fin M, k ≠ a → k ≠ b → w' k = w k then K (w' a) (w' b) (w a) (w b) else 0

/-- Rank-1 Temperley-Lieb operator `e_{(a, b)} = |ψ⟩_{a, b}⟨ψ|_{a, b}` on slots `(a, b)`. -/
noncomputable def ePair (M : ℕ) (q : ℝ) (a b : Fin M) (hab : a ≠ b) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  twoSiteOp M a b hab (fun a' b' a0 b0 => psiVec q a' b' * psiVec q a0 b0)

/-- Local adjacent Temperley-Lieb generator `e_p` on bond `(p, p + 1)` of `(ℝ^2)^{⊗ M}`. -/
noncomputable def eOp (M : ℕ) (q : ℝ) (p : Fin (M - 1)) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  ePair M q
    ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.sub_le M 1)⟩
    ⟨p.val + 1, Nat.add_lt_of_lt_sub p.isLt⟩
    (fun h => Nat.ne_of_lt (Nat.lt_succ_self p.val) (congrArg Fin.val h))

/-- Local two-qubit Hecke generator `T_p = q⁻¹ I - e_p`. -/
noncomputable def heckeT (M : ℕ) (q : ℝ) (p : Fin (M - 1)) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  q⁻¹ • (1 : Matrix (SpinBasis M) (SpinBasis M) ℝ) - eOp M q p

/-- Hamming weight (number of `true` bits) of a bitstring. -/
def hammingWeight {M : ℕ} (w : SpinBasis M) : ℕ :=
  (Finset.univ.filter (fun k : Fin M => w k = true)).card

/-- Sum of 1-based positions of `true` bits in a bitstring. -/
def posSum {M : ℕ} (w : SpinBasis M) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin M => w k = true), (k.val + 1)

/-- Unnormalized spin-`l/2` basis vector `|s⟩` in `SpinBasis l`. -/
noncomputable def ketCoeff (l : ℕ) (q : ℝ) (s : ℕ) (w : SpinBasis l) : ℝ :=
  if hammingWeight w = s then
    (Real.sqrt q) ^ (2 * (posSum w : ℤ) - (s : ℤ) * ((l : ℤ) + 1))
  else 0

/-- Normalized spin-`l/2` basis ket `|s⟩_norm = [l; s]_q⁻¹ |s⟩`. -/
noncomputable def ketNormCoeff (l : ℕ) (q : ℝ) (s : ℕ) (w : SpinBasis l) : ℝ :=
  (qBinom q l s)⁻¹ * ketCoeff l q s w

/-- Fused two-site occupation state space `{0, ..., l} × {0, ..., l}`. -/
abbrev TwoSite (l : ℕ) := Fin (l + 1) × Fin (l + 1)

/-- Left site projection `Fin (2 * l) → Bool` to `Fin l → Bool`. -/
def splitLeft {l : ℕ} (w : SpinBasis (2 * l)) : SpinBasis l :=
  fun k => w ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left l Nat.two_pos)⟩

/-- Right site projection `Fin (2 * l) → Bool` to `Fin l → Bool`. -/
def splitRight {l : ℕ} (w : SpinBasis (2 * l)) : SpinBasis l :=
  fun k => w ⟨l + k.val, Nat.two_mul l ▸ Nat.add_lt_add_left k.isLt l⟩

/-- Unnormalized two-site dual bra `⟨r, s| = ⟨r| ⊗ ⟨s|`. -/
noncomputable def twoKet (l : ℕ) (q : ℝ) (p : TwoSite l) (w : SpinBasis (2 * l)) : ℝ :=
  ketCoeff l q p.1.val (splitLeft w) * ketCoeff l q p.2.val (splitRight w)

/-- Normalized two-site ket `|r, s⟩_norm = |r⟩_norm ⊗ |s⟩_norm`. -/
noncomputable def twoKetNorm (l : ℕ) (q : ℝ) (p : TwoSite l) (w : SpinBasis (2 * l)) : ℝ :=
  ketNormCoeff l q p.1.val (splitLeft w) * ketNormCoeff l q p.2.val (splitRight w)

/-- Matrix elements `⟨r_L, s_L | X | r_R, s_R⟩_norm` of an operator `X` on `(ℝ^2)^{⊗ 2l}`
restricted to `V_{l/2} ⊗ V_{l/2}`. -/
noncomputable def fusedMatEl (l : ℕ) (q : ℝ)
    (X : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR =>
    ∑ w' : SpinBasis (2 * l), ∑ w : SpinBasis (2 * l),
      twoKet l q pL w' * X w' w * twoKetNorm l q pR w

/-- Layer `A_d = ∏_{k=0}^d e_{l - 1 - d + 2k}` for the diamond word `D_r`. -/
noncomputable def layerA (l : ℕ) (q : ℝ) (d : ℕ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if hdl : d < l then
    (List.finRange (d + 1)).foldr
      (fun k acc =>
        eOp (2 * l) q
          ⟨l - 1 - d + 2 * k.val,
            Nat.lt_of_le_of_lt
              (Nat.add_le_add_left
                (Nat.two_mul k.val ▸ Nat.add_le_add (Nat.le_of_lt_succ k.isLt) (Nat.le_of_lt_succ k.isLt))
                (l - 1 - d))
              ((((Nat.add_assoc (l - 1 - d) d d).symm.trans
                  (congrArg (· + d) (Nat.sub_add_cancel (Nat.le_sub_one_of_lt hdl)))).symm) ▸
                (((Nat.sub_add_comm (Nat.lt_of_le_of_lt (Nat.zero_le d) hdl)).symm.trans
                  (congrArg (· - 1) (Nat.two_mul l).symm)) ▸
                  Nat.add_lt_add_left hdl (l - 1)))⟩ * acc)
      1
  else 1

/-- Left half `A_0 A_1 ... A_{r - 2}` of the diamond word `D_r`. -/
noncomputable def diamondHalf (l r : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  (List.range (r - 1)).foldr (fun d acc => layerA l q d * acc) 1

/-- Right half `A_{r - 2} ... A_1 A_0` of the diamond word `D_r`. -/
noncomputable def diamondHalfRev (l r : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  (List.range (r - 1)).foldl (fun acc d => layerA l q d * acc) 1

/-- The `r^2`-generator Temperley-Lieb diamond word `D_r = A_0 ... A_{r-1} ... A_0`, with `D_0 = 1`. -/
noncomputable def diamondOp (l r : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if r = 0 then 1
  else diamondHalf l r q * layerA l q (r - 1) * diamondHalfRev l r q

/-- Fused Temperley-Lieb generator `e_i^{(l; r)}` in the fused two-site basis `TwoSite l`. -/
noncomputable def fusedE (l r : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  fusedMatEl l q (diamondOp l r q)

/-- Diagonal similarity conjugation `U X U⁻¹` on `TwoSite l`. -/
noncomputable def simConj (l : ℕ) (q : ℝ) (X : Matrix (TwoSite l) (TwoSite l) ℝ) :
    Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR =>
    q ^ ((l : ℤ) * ((pL.2.val : ℤ) - (pR.2.val : ℤ))) * X pL pR

/-- Similarity-transformed fused generator `M_{i, i+1}^{(l; r)} = -U e_i^{(l; r)} U⁻¹`. -/
noncomputable def fusedM (l r : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  -simConj l q (fusedE l r q)

/-- Matsui's `l`-parameter linear combination `M_{i, i+1}^{(l)}(c; q)` in sign-rectified coordinates. -/
noncomputable def combM (l : ℕ) (q : ℝ) (c : Fin l → ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  ∑ r : Fin l, (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * c r) • fusedM l (r.val + 1) q

/-- Particle-conserving off-diagonal pair: `r_L + s_L = r_R + s_R` and `(r_L, s_L) ≠ (r_R, s_R)`. -/
def IsParticleConservingOffDiag {l : ℕ} (row col : TwoSite l) : Prop :=
  row.1.val + row.2.val = col.1.val + col.2.val ∧ row ≠ col

/-- Valid continuous-time Markov generator: zero column sums, nonnegative off-diagonals,
nonpositive diagonals. -/
def IsMarkovGen {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) : Prop :=
  (∀ col, ∑ row : TwoSite l, M row col = 0) ∧
  (∀ row col, row ≠ col → 0 ≤ M row col) ∧
  (∀ col, M col col ≤ 0)

/-- Strictly positive particle-conserving Markov generator. -/
def IsStrictlyPosGen {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) : Prop :=
  IsMarkovGen M ∧
  (∀ row col, IsParticleConservingOffDiag row col → 0 < M row col) ∧
  (∀ col : TwoSite l, (col.1.val, col.2.val) ≠ (0, 0) → (col.1.val, col.2.val) ≠ (l, l) →
    M col col < 0)

/-- Matsui's original rescaled parameters `b̃_r^{(l)} = (-1)^{r - 1} c_r`. -/
def bTilde {l : ℕ} (c : Fin l → ℝ) (r : Fin l) : ℝ :=
  (-1 : ℝ) ^ r.val * c r

/-- Verbatim inequalities of Matsui Conjecture 1 (Eqs. (34)-(35) of Matsui 2015). -/
def matsuiConj1Ineqs (l : ℕ) (q : ℝ) (c : Fin l → ℝ) : Prop :=
  (∀ r : Fin l, 0 < (-1 : ℝ) ^ r.val * bTilde c r) ∧
  (∀ (s : ℕ), 1 ≤ s → s < l → ∀ (i : Fin l), i.val + 1 + s ≤ l →
    0 < ∑ k ∈ Finset.range (s + 1),
      q ^ ((s - 1) * k) * qBinom q s k *
        (if h : i.val + k < l then bTilde c ⟨i.val + k, h⟩ else 0) * (-1 : ℝ) ^ i.val)

/-- Row-sweep operator `S_a = T_{l - a + m - 1} ... T_{l - a}`. -/
noncomputable def sweepOp (l m a : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if h : m ≤ l ∧ a < m then
    (List.finRange m).foldl
      (fun acc b =>
        heckeT (2 * l) q
          ⟨l - 1 - a + b.val,
            ((Nat.sub_add_comm (Nat.lt_of_le_of_lt (Nat.zero_le a) (Nat.lt_of_lt_of_le h.2 h.1))).symm.trans
              (congrArg (· - 1) (Nat.two_mul l).symm)) ▸
              Nat.add_lt_add_of_le_of_lt (Nat.sub_le (l - 1) a) (Nat.lt_of_lt_of_le b.isLt h.1)⟩ * acc)
      1
  else 1

/-- Rectangular `m^2`-crossing Hecke braid operator `B_m = S_{m-1} ... S_0`. -/
noncomputable def rectBraid (l m : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if m ≤ l then
    (List.finRange m).foldl (fun acc a => sweepOp l m a.val q * acc) 1
  else 1

/-- Fused rectangular Hecke braid operator `B̂_m = (Y^{(l)} ⊗ Y^{(l)}) B_m (Y^{(l)} ⊗ Y^{(l)})`. -/
noncomputable def fusedBraid (l m : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  fusedMatEl l q (rectBraid l m q)

/-- Local leftward-hopping capacity `C(r, s) = min(s, l - r)`. -/
def localCap (l : ℕ) (r s : Fin (l + 1)) : ℕ :=
  min s.val (l - r.val)

/-- Exact `q → 0⁺` multi-state TASEP limit generator `M^{(l), TASEP}(a)`. -/
noncomputable def tasepLimitM (l : ℕ) (a : Fin l → ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun row col =>
    if row.1.val + row.2.val = col.1.val + col.2.val then
      if row = col then
        if 1 ≤ localCap l col.1 col.2 then
          -(if h : 0 < l then a ⟨0, h⟩ else 0)
        else 0
      else if col.1.val < row.1.val then
        let x := row.1.val - col.1.val
        let C := localCap l col.1 col.2
        if x < C then
          (if h1 : x - 1 < l then a ⟨x - 1, h1⟩ else 0) -
          (if h2 : x < l then a ⟨x, h2⟩ else 0)
        else
          (if h1 : x - 1 < l then a ⟨x - 1, h1⟩ else 0)
      else 0
    else 0

/-- Strict leftward-hopping multi-state TASEP predicate. -/
def IsStrictLeftTASEP {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) : Prop :=
  IsMarkovGen M ∧
  (∀ row col : TwoSite l, row.1.val < col.1.val → M row col = 0) ∧
  (∀ row col : TwoSite l, row.1.val + row.2.val = col.1.val + col.2.val →
    col.1.val < row.1.val → 0 < M row col) ∧
  (∀ col : TwoSite l, 1 ≤ localCap l col.1 col.2 → M col col < 0)

end MatsuiMultistateASEP

open MatsuiMultistateASEP Asymptotics Filter Topology

/-- Theorem 1(b): Disproof of Matsui Conjecture 1 (Eqs. (34)-(35)) for every `l ≥ 2`,
every `0 < q < 1`, and every `γ ∈ (q^l, 1)` via the geometric family `c_r = γ^{r - 1}`. -/
theorem matsui_theorem1_disproof_conj1 (l : ℕ) (hl : 2 ≤ l) (q γ : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hγ0 : q ^ l < γ) (hγ1 : γ < 1) :
    let c : Fin l → ℝ := fun r => γ ^ r.val
    matsuiConj1Ineqs l q c ∧
    combM l q c (⟨0, Nat.zero_lt_succ l⟩, ⟨2, Nat.lt_succ_of_le hl⟩)
      (⟨1, Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩,
       ⟨1, Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩) < 0 ∧
    ¬ IsMarkovGen (combM l q c) := by
  sorry

/-- Theorem 2: Exact Braid-Fusion Identity expressing the fused `m^2`-crossing rectangular
Hecke braid operator `B̂_m` as an alternating `q`-binomial sum of fused Temperley-Lieb
generators `e_i^{(l; k)}` uniformly for all `l ≥ 1`, `1 ≤ m ≤ l`, and `q > 0`. -/
theorem matsui_theorem2_braid_fusion_identity (l m : ℕ) (hl : 1 ≤ l) (hm1 : 1 ≤ m) (hml : m ≤ l)
    (q : ℝ) (hq : 0 < q) :
    fusedBraid l m q =
      ∑ k ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ k * q ^ (-((m * (m - k) : ℕ) : ℤ)) * qBinom q m k) • fusedE l k q := by
  sorry

/-- Theorem 3: Exact simplicial positivity cone characterization for every `l ≥ 1` and `q > 0`,
with `l` top-row facets `L_top` and fused-braid extreme rays `extremeRay`. -/
theorem matsui_theorem3_simplicial_positivity_cone (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q)
    (c : Fin l → ℝ) :
    let qt := min q q⁻¹
    (IsMarkovGen (combM l q c) ↔ ∀ i : Fin l, 0 ≤ L_top l i c qt) ∧
    (IsStrictlyPosGen (combM l q c) ↔ ∀ i : Fin l, 0 < L_top l i c qt) ∧
    (c = ∑ m : Fin l, L_top l m c qt • extremeRay l qt m) := by
  sorry

/-- Theorem 4(a)-(b): Exact `O(q²)` convergence as `q → 0⁺` to the capacity-truncated
multi-state TASEP limit, sharp monotone positivity simplex `a₁ ≥ ... ≥ a_l ≥ 0`, and
disproof of Conjecture 2 independent controllability for every `l ≥ 3`. -/
theorem matsui_theorem4_tasep_limit_and_simplex :
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ) (row col : TwoSite l),
      (fun q : ℝ => combM l q (fun r => q ^ ((r.val + 1) * l) * a r) row col -
        tasepLimitM l a row col) =O[nhdsWithin 0 (Set.Ioi 0)] (fun q : ℝ => q ^ 2)) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (a : Fin l → ℝ),
      (IsMarkovGen (tasepLimitM l a) ↔
        (∀ i : Fin l, 0 ≤ a i) ∧ ∀ i j : Fin l, i ≤ j → a j ≤ a i) ∧
      (IsStrictLeftTASEP (tasepLimitM l a) ↔
        (∀ i : Fin l, 0 < a i) ∧ ∀ i j : Fin l, i < j → a j < a i)) ∧
    (∀ (l : ℕ) (hl : 3 ≤ l),
      ∃ a : Fin l → ℝ, a ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hl⟩ = 1 ∧
        (∀ i : Fin l, 0 < i.val → 0 < a i ∧ a i < 1) ∧
        ¬ IsMarkovGen (tasepLimitM l a)) := by
  sorry

/-- Corollary 6.2: Mirror `q → +∞` rightward-hopping multi-state TASEP limit. -/
theorem matsui_cor6_2_mirror_tasep (l : ℕ) (hl : 1 ≤ l) (a : Fin l → ℝ) (row col : TwoSite l) :
    Filter.Tendsto
      (fun q : ℝ => combM l q (fun r => q ^ (-(((r.val + 1) * l : ℕ) : ℤ)) * a r) row col)
      Filter.atTop (nhds (tasepLimitM l a (row.2, row.1) (col.2, col.1))) := by
  sorry
