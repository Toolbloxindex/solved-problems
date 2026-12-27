module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Real.Sqrt
public import MatsuiMultistateASEP.QBinom

@[expose] public section

namespace MatsuiMultistateASEP

open Finset Matrix

/-!
# Fused Temperley-Lieb Generators, Diamond Identity, Closed-Form Matrix Elements, and `q ↔ q⁻¹` Symmetry

Constructs the spin-`1/2` Temperley-Lieb generators `eOp`, Hecke generators `heckeT`,
Jones-Wenzl `q`-symmetrizer `Y_sym`, the `r^2`-generator diamond operator `diamondOp`,
the nested-arch operator `nestedArchOp`, the fused generators `fusedE` / `fusedM`, the
`l`-parameter linear combination `combM`, and faithful Markov generator predicates
`IsMarkovGen` / `IsStrictlyPosGen`. Proves Propositions 2.2 & 2.3 and Corollary 2.4.
-/

/-- Computational basis of `M` spin-1/2 qubits: bitstrings `Fin M → Bool` (`false = 0`, `true = 1`). -/
abbrev SpinBasis (M : ℕ) := Fin M → Bool

/-- Two-qubit Temperley-Lieb singlet vector `|ψ⟩ = q^{-1/2}|01⟩ - q^{1/2}|10⟩` (real for `q > 0`). -/
noncomputable def psiVec (q : ℝ) : Bool → Bool → ℝ
  | false, true => (Real.sqrt q)⁻¹
  | true, false => -Real.sqrt q
  | _, _ => 0

/-- General two-site operator acting via kernel `K` on slots `(a, b)` (`a ≠ b`) and identity elsewhere. -/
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

/-- Local two-qubit Hecke generator `T_p = q⁻¹ I - e_p` (entrywise nonnegative for `0 < q ≤ 1`). -/
noncomputable def heckeT (M : ℕ) (q : ℝ) (p : Fin (M - 1)) :
    Matrix (SpinBasis M) (SpinBasis M) ℝ :=
  q⁻¹ • (1 : Matrix (SpinBasis M) (SpinBasis M) ℝ) - eOp M q p

/-- Hamming weight (number of `true` bits) of a bitstring. -/
def hammingWeight {M : ℕ} (w : SpinBasis M) : ℕ :=
  (Finset.univ.filter (fun k : Fin M => w k = true)).card

/-- Sum of 1-based positions of `true` bits in a bitstring. -/
def posSum {M : ℕ} (w : SpinBasis M) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin M => w k = true), (k.val + 1)

/-- Unnormalized spin-`l/2` basis vector `|s⟩` (Eq. 2.7) in `SpinBasis l`. -/
noncomputable def ketCoeff (l : ℕ) (q : ℝ) (s : ℕ) (w : SpinBasis l) : ℝ :=
  if hammingWeight w = s then
    (Real.sqrt q) ^ (2 * (posSum w : ℤ) - (s : ℤ) * ((l : ℤ) + 1))
  else 0

/-- Normalized spin-`l/2` basis ket `|s⟩_norm = [l; s]_q⁻¹ |s⟩` (Eq. 2.8). -/
noncomputable def ketNormCoeff (l : ℕ) (q : ℝ) (s : ℕ) (w : SpinBasis l) : ℝ :=
  (qBinom q l s)⁻¹ * ketCoeff l q s w

/-- Explicit Jones-Wenzl `q`-symmetrizer `Y^{(l)} = ∑_{s=0}^l |s⟩_norm ⟨s|` (Eq. 2.9). -/
noncomputable def Y_sym (l : ℕ) (q : ℝ) : Matrix (SpinBasis l) (SpinBasis l) ℝ :=
  Matrix.of fun w' w => ∑ s : Fin (l + 1), ketNormCoeff l q s.val w' * ketCoeff l q s.val w

/-- Fused two-site occupation state space `{0, ..., l} × {0, ..., l}`. -/
abbrev TwoSite (l : ℕ) := Fin (l + 1) × Fin (l + 1)

/-- Left site projection `Fin (2 * l) → Bool` to `Fin l → Bool`. -/
def splitLeft {l : ℕ} (w : SpinBasis (2 * l)) : SpinBasis l :=
  fun k => w ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_mul_of_pos_left l Nat.two_pos)⟩

/-- Right site projection `Fin (2 * l) → Bool` to `Fin l → Bool`. -/
def splitRight {l : ℕ} (w : SpinBasis (2 * l)) : SpinBasis l :=
  fun k => w ⟨l + k.val, Nat.two_mul l ▸ Nat.add_lt_add_left k.isLt l⟩

/-- Concatenate two `l`-qubit bitstrings into a `2 * l`-qubit bitstring. -/
def joinSpin {l : ℕ} (wL wR : SpinBasis l) : SpinBasis (2 * l) :=
  fun k => if h : k.val < l then wL ⟨k.val, h⟩ else wR ⟨k.val - l, by omega⟩

/-- Equivalence splitting `SpinBasis (2 * l)` into left and right `l`-qubit sites. -/
def spinSplitEquiv (l : ℕ) : SpinBasis (2 * l) ≃ SpinBasis l × SpinBasis l where
  toFun w := (splitLeft w, splitRight w)
  invFun p := joinSpin p.1 p.2
  left_inv w := by
    ext k
    dsimp [joinSpin, splitLeft, splitRight]
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    apply Prod.ext
    · ext k; simp [splitLeft, joinSpin, k.isLt]
    · ext k; simp [splitRight, joinSpin]

/-- Unnormalized two-site dual bra `⟨r, s| = ⟨r| ⊗ ⟨s|`. -/
noncomputable def twoKet (l : ℕ) (q : ℝ) (p : TwoSite l) (w : SpinBasis (2 * l)) : ℝ :=
  ketCoeff l q p.1.val (splitLeft w) * ketCoeff l q p.2.val (splitRight w)

/-- Normalized two-site ket `|r, s⟩_norm = |r⟩_norm ⊗ |s⟩_norm`. -/
noncomputable def twoKetNorm (l : ℕ) (q : ℝ) (p : TwoSite l) (w : SpinBasis (2 * l)) : ℝ :=
  ketNormCoeff l q p.1.val (splitLeft w) * ketNormCoeff l q p.2.val (splitRight w)

/-- Matrix elements `⟨r_L, s_L | X | r_R, s_R⟩_norm` of an operator `X` on `(ℝ^2)^{⊗ 2l}`
restricted to `V_{l/2} ⊗ V_{l/2}` (Eq. 2.10). -/
noncomputable def fusedMatEl (l : ℕ) (q : ℝ)
    (X : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR =>
    ∑ w' : SpinBasis (2 * l), ∑ w : SpinBasis (2 * l),
      twoKet l q pL w' * X w' w * twoKetNorm l q pR w

/-- Layer `A_d = ∏_{k=0}^d e_{l - 1 - d + 2k}` (0-based) for the diamond word `D_r` (Eq. 2.13). -/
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

/-- The `r^2`-generator Temperley-Lieb diamond word `D_r = A_0 ... A_{r-1} ... A_0` (Eq. 2.13),
with `D_0 = 1`. -/
noncomputable def diamondOp (l r : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if r = 0 then 1
  else diamondHalf l r q * layerA l q (r - 1) * diamondHalfRev l r q

/-- The `r`-fold nested-arch operator `∏_{t=1}^r e_{(l - t + 1, l + t)}` (0-based: `(l - 1 - t, l + t)`). -/
noncomputable def nestedArchOp (l r : ℕ) (q : ℝ) :
    Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ :=
  if hrl : r ≤ l then
    (List.finRange r).foldr
      (fun t acc =>
        ePair (2 * l) q ⟨l - 1 - t.val, by omega⟩ ⟨l + t.val, by omega⟩
          (by simp [Fin.ext_iff]; omega) * acc)
      1
  else 1

/-- Fused Temperley-Lieb generator `e_i^{(l; r)} = (Y^{(l)} ⊗ Y^{(l)}) D_r (Y^{(l)} ⊗ Y^{(l)})`
expressed in the fused two-site basis `TwoSite l` (`r = 0` gives identity `1`). -/
noncomputable def fusedE (l r : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  fusedMatEl l q (diamondOp l r q)

/-- Diagonal similarity conjugation `U X U⁻¹` on `TwoSite l` (Eq. 2.16). -/
noncomputable def simConj (l : ℕ) (q : ℝ) (X : Matrix (TwoSite l) (TwoSite l) ℝ) :
    Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR =>
    q ^ ((l : ℤ) * ((pL.2.val : ℤ) - (pR.2.val : ℤ))) * X pL pR

/-- Similarity-transformed fused generator `M_{i, i+1}^{(l; r)} = -U e_i^{(l; r)} U⁻¹` (Eq. 1.1). -/
noncomputable def fusedM (l r : ℕ) (q : ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  -simConj l q (fusedE l r q)

/-- Matsui's `l`-parameter linear combination `M_{i, i+1}^{(l)}(c; q)` in sign-rectified
coordinates `c_r = (-1)^{r-1} b̃_r^{(l)}` (`b_r^{(l)} = [l; r]_q (-1)^{r-1} c_r`, Eq. 1.2). -/
noncomputable def combM (l : ℕ) (q : ℝ) (c : Fin l → ℝ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  ∑ r : Fin l, (qBinom q l (r.val + 1) * (-1 : ℝ) ^ r.val * c r) • fusedM l (r.val + 1) q

/-- Site-exchange permutation matrix `P_swap |r, s⟩ = |s, r⟩` on `TwoSite l`. -/
def swapMatrix (l : ℕ) : Matrix (TwoSite l) (TwoSite l) ℝ :=
  Matrix.of fun pL pR => if pL = (pR.2, pR.1) then 1 else 0

/-- Particle-conserving off-diagonal pair: `r_L + s_L = r_R + s_R` and `(r_L, s_L) ≠ (r_R, s_R)`. -/
def IsParticleConservingOffDiag {l : ℕ} (row col : TwoSite l) : Prop :=
  row.1.val + row.2.val = col.1.val + col.2.val ∧ row ≠ col

/-- Valid continuous-time Markov generator: zero column sums, nonnegative off-diagonals,
nonpositive diagonals (matching Matsui's master-equation convention `d/dt |P⟩ = M |P⟩`). -/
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

/-! ### Helper lemmas for `Real.sqrt` powers and `ketCoeff` biorthogonality -/

theorem sqrt_zpow_two_mul {q : ℝ} (hq : 0 < q) (n : ℤ) :
    (Real.sqrt q) ^ (2 * n) = q ^ n := by
  rw [zpow_mul, zpow_two, Real.mul_self_sqrt (le_of_lt hq)]

/-- Bijection between `SpinBasis l` and subsets of `Fin l`. -/
def spinFinsetEquiv (l : ℕ) : SpinBasis l ≃ Finset (Fin l) where
  toFun w := Finset.univ.filter (fun k => w k = true)
  invFun S := fun k => decide (k ∈ S)
  left_inv w := by
    ext k
    simp [Bool.decide_eq_true]
  right_inv S := by
    ext k
    simp

theorem ketCoeff_nonneg {l : ℕ} {q : ℝ} (hq : 0 < q) (s : ℕ) (w : SpinBasis l) :
    0 ≤ ketCoeff l q s w := by
  unfold ketCoeff
  split_ifs
  · exact le_of_lt (zpow_pos (Real.sqrt_pos.mpr hq) _)
  · exact le_refl 0

theorem ketNormCoeff_nonneg {l : ℕ} {q : ℝ} (hq : 0 < q) (s : ℕ) (w : SpinBasis l) :
    0 ≤ ketNormCoeff l q s w :=
  mul_nonneg (inv_nonneg.mpr (qBinom_nonneg hq l s)) (ketCoeff_nonneg hq s w)

theorem twoKet_nonneg {l : ℕ} {q : ℝ} (hq : 0 < q) (p : TwoSite l) (w : SpinBasis (2 * l)) :
    0 ≤ twoKet l q p w :=
  mul_nonneg (ketCoeff_nonneg hq p.1.val _) (ketCoeff_nonneg hq p.2.val _)

theorem twoKetNorm_nonneg {l : ℕ} {q : ℝ} (hq : 0 < q) (p : TwoSite l) (w : SpinBasis (2 * l)) :
    0 ≤ twoKetNorm l q p w :=
  mul_nonneg (ketNormCoeff_nonneg hq p.1.val _) (ketNormCoeff_nonneg hq p.2.val _)

theorem ketCoeff_inner_ketCoeff (l : ℕ) {q : ℝ} (hq : 0 < q) (r s : ℕ) :
    ∑ w : SpinBasis l, ketCoeff l q r w * ketCoeff l q s w =
      if r = s then qBinom q l s else 0 := by
  by_cases hrs : r = s
  · subst hrs
    rw [ite_eq_left rfl]
    have hq0 : q ≠ 0 := ne_of_gt hq
    have hsq : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
    have hsum :
        ∑ w : SpinBasis l, ketCoeff l q r w * ketCoeff l q r w =
          q ^ (-((r * (l + 1) : ℕ) : ℤ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin l)).powersetCard r,
              q ^ (2 * ∑ p ∈ S, (p.val + 1)) := by
      rw [Finset.mul_sum]
      rw [Fintype.sum_equiv (spinFinsetEquiv l)
        (fun w => ketCoeff l q r w * ketCoeff l q r w)
        (fun S => if S.card = r then
          q ^ (-((r * (l + 1) : ℕ) : ℤ)) * q ^ (2 * ∑ p ∈ S, (p.val + 1)) else 0)]
      · rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
        have hpow : (Finset.univ : Finset (Fin l)).powerset = Finset.univ := by
          ext S; simp
        rw [hpow]
      · intro w
        unfold ketCoeff hammingWeight posSum spinFinsetEquiv
        simp only [Equiv.coe_fn_mk]
        split_ifs with hw
        · rw [← zpow_add₀ hsq]
          have he :
              (2 * ((∑ k ∈ Finset.univ.filter (fun k => w k = true), (k.val + 1) : ℕ) : ℤ) -
                  (r : ℤ) * ((l : ℤ) + 1)) +
              (2 * ((∑ k ∈ Finset.univ.filter (fun k => w k = true), (k.val + 1) : ℕ) : ℤ) -
                  (r : ℤ) * ((l : ℤ) + 1)) =
              2 * ((2 * (∑ k ∈ Finset.univ.filter (fun k => w k = true), (k.val + 1)) : ℤ) -
                  ((r * (l + 1) : ℕ) : ℤ)) := by push_cast; ring
          rw [he, sqrt_zpow_two_mul hq, ← zpow_natCast, ← zpow_add₀ hq0]
          congr 1; push_cast; ring
        · simp
    rw [hsum, lemma2_1_subset_qbinom l r q hq, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hq0]
    simp
  · rw [ite_eq_right hrs]
    apply Finset.sum_eq_zero
    intro w _
    unfold ketCoeff
    split_ifs with h1 h2
    · exact False.elim (hrs (h1.symm.trans h2))
    · simp
    · simp
    · simp

theorem ketCoeff_inner_ketNormCoeff (l : ℕ) {q : ℝ} (hq : 0 < q) (r s : ℕ) (hs : s ≤ l) :
    ∑ w : SpinBasis l, ketCoeff l q r w * ketNormCoeff l q s w =
      if r = s then 1 else 0 := by
  have h :
      ∑ w : SpinBasis l, ketCoeff l q r w * ketNormCoeff l q s w =
        (qBinom q l s)⁻¹ * ∑ w : SpinBasis l, ketCoeff l q r w * ketCoeff l q s w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    unfold ketNormCoeff
    ring
  rw [h, ketCoeff_inner_ketCoeff l hq r s]
  split_ifs with hrs
  · exact inv_mul_cancel₀ (qBinom_ne_zero hq hs)
  · simp

theorem twoKet_inner_twoKetNorm (l : ℕ) {q : ℝ} (hq : 0 < q) (pL pR : TwoSite l) :
    ∑ w : SpinBasis (2 * l), twoKet l q pL w * twoKetNorm l q pR w =
      if pL = pR then 1 else 0 := by
  rw [Fintype.sum_equiv (spinSplitEquiv l)
    (fun w => twoKet l q pL w * twoKetNorm l q pR w)
    (fun p => (ketCoeff l q pL.1.val p.1 * ketNormCoeff l q pR.1.val p.1) *
      (ketCoeff l q pL.2.val p.2 * ketNormCoeff l q pR.2.val p.2))]
  · rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum,
      ketCoeff_inner_ketNormCoeff l hq pL.1.val pR.1.val (Nat.lt_succ_iff.mp pR.1.isLt),
      ketCoeff_inner_ketNormCoeff l hq pL.2.val pR.2.val (Nat.lt_succ_iff.mp pR.2.isLt)]
    by_cases h1 : pL.1.val = pR.1.val <;> by_cases h2 : pL.2.val = pR.2.val
    · have hp : pL = pR := Prod.ext (Fin.ext h1) (Fin.ext h2)
      subst hp; simp
    · have hp : pL ≠ pR := fun h => h2 (congrArg (fun x => x.2.val) h)
      simp [h2, hp]
    · have hp : pL ≠ pR := fun h => h1 (congrArg (fun x => x.1.val) h)
      simp [h1, hp]
    · have hp : pL ≠ pR := fun h => h1 (congrArg (fun x => x.1.val) h)
      simp [h1, hp]
  · intro w
    unfold twoKet twoKetNorm spinSplitEquiv
    simp only [Equiv.coe_fn_mk]
    ring

/-! ### Jones-Wenzl `q`-symmetrizer properties (Eq. 2.9) -/

theorem Y_sym_mul_self (l : ℕ) {q : ℝ} (hq : 0 < q) :
    Y_sym l q * Y_sym l q = Y_sym l q := by
  ext w' w
  simp only [Matrix.mul_apply, Y_sym, Matrix.of_apply]
  trans ∑ s : Fin (l + 1), ∑ t : Fin (l + 1),
      ketNormCoeff l q s.val w' * ketCoeff l q t.val w *
        ∑ u : SpinBasis l, ketCoeff l q s.val u * ketNormCoeff l q t.val u
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro u _
    ring
  · apply Finset.sum_congr rfl
    intro s _
    have hinner :
        ∑ t : Fin (l + 1),
            ketNormCoeff l q s.val w' * ketCoeff l q t.val w *
              ∑ u : SpinBasis l, ketCoeff l q s.val u * ketNormCoeff l q t.val u =
          ∑ t : Fin (l + 1),
            if s = t then ketNormCoeff l q s.val w' * ketCoeff l q t.val w else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [ketCoeff_inner_ketNormCoeff l hq s.val t.val (Nat.lt_succ_iff.mp t.isLt)]
      by_cases hst : s = t
      · subst hst; simp
      · have hval : s.val ≠ t.val := fun h => hst (Fin.ext h)
        simp [hst, hval]
    rw [hinner]
    simp

theorem Y_sym_transpose (l : ℕ) (q : ℝ) : (Y_sym l q)ᵀ = Y_sym l q := by
  ext w' w
  simp only [Matrix.transpose_apply, Y_sym, Matrix.of_apply, ketNormCoeff]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem Y_sym_nonneg (l : ℕ) {q : ℝ} (hq : 0 < q) (w' w : SpinBasis l) :
    0 ≤ Y_sym l q w' w := by
  simp only [Y_sym, Matrix.of_apply]
  exact Finset.sum_nonneg fun s _ =>
    mul_nonneg (ketNormCoeff_nonneg hq s.val w') (ketCoeff_nonneg hq s.val w)

theorem fusedMatEl_one (l : ℕ) {q : ℝ} (hq : 0 < q) :
    fusedMatEl l q (1 : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ) = 1 := by
  ext pL pR
  simp only [fusedMatEl, Matrix.of_apply, Matrix.one_apply]
  have h :
      ∑ w' : SpinBasis (2 * l), ∑ w : SpinBasis (2 * l),
          twoKet l q pL w' * (if w' = w then 1 else 0) * twoKetNorm l q pR w =
        ∑ w : SpinBasis (2 * l), twoKet l q pL w * twoKetNorm l q pR w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    simp [mul_ite]
  rw [h, twoKet_inner_twoKetNorm l hq pL pR]

theorem fusedMatEl_add (l : ℕ) (q : ℝ)
    (X Z : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ) :
    fusedMatEl l q (X + Z) = fusedMatEl l q X + fusedMatEl l q Z := by
  ext pL pR
  simp only [fusedMatEl, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem fusedMatEl_smul (l : ℕ) (q a : ℝ)
    (X : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ) :
    fusedMatEl l q (a • X) = a • fusedMatEl l q X := by
  ext pL pR
  simp only [fusedMatEl, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w' _
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem fusedE_zero (l : ℕ) {q : ℝ} (hq : 0 < q) : fusedE l 0 q = 1 := by
  simp [fusedE, diamondOp, fusedMatEl_one l hq]

/-! ### Proposition 2.2: Diamond-to-Nested-Arch Operator Identity -/

/-- Product of rank-1 `ePair` operators along a list of pairs `(a, b)`. -/
private noncomputable def ePairProd (M : ℕ) (q : ℝ) :
    List (Fin M × Fin M) → Matrix (SpinBasis M) (SpinBasis M) ℝ
  | [] => 1
  | (a, b) :: rest =>
    if h : a ≠ b then ePair M q a b h * ePairProd M q rest else ePairProd M q rest

/-- List of all endpoints appearing in a list of pairs. -/
private def pairIndices {M : ℕ} : List (Fin M × Fin M) → List (Fin M)
  | [] => []
  | (a, b) :: rest => a :: b :: pairIndices rest

private theorem mem_pairIndices_iff {M : ℕ} (L : List (Fin M × Fin M)) (j : Fin M) :
    j ∈ pairIndices L ↔ ∃ p ∈ L, j = p.1 ∨ j = p.2 := by
  induction L with
  | nil => simp [pairIndices]
  | cons q tl ih =>
    rcases q with ⟨a, b⟩
    simp only [pairIndices, List.mem_cons, ih]
    constructor
    · rintro (h1 | h2 | ⟨p, hp, h⟩)
      · exact ⟨(a, b), Or.inl rfl, Or.inl h1⟩
      · exact ⟨(a, b), Or.inl rfl, Or.inr h2⟩
      · exact ⟨p, Or.inr hp, h⟩
    · rintro ⟨p, rfl | hp, h⟩
      · rcases h with rfl | rfl
        · left; rfl
        · right; left; rfl
      · right; right; exact ⟨p, hp, h⟩

private theorem pairIndices_map_nodup {M : ℕ} {α : Type*} (xs : List α) (f : α → Fin M × Fin M)
    (hxs : xs.Nodup)
    (hdisj : ∀ x ∈ xs, (f x).1 ≠ (f x).2)
    (hsep : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y →
      (f x).1 ≠ (f y).1 ∧ (f x).1 ≠ (f y).2 ∧ (f x).2 ≠ (f y).1 ∧ (f x).2 ≠ (f y).2) :
    (pairIndices (xs.map f)).Nodup := by
  induction xs with
  | nil => simp [pairIndices]
  | cons a tl ih =>
    rw [List.nodup_cons] at hxs
    simp only [List.map_cons, pairIndices, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨hdisj a List.mem_cons_self, ?_⟩, ?_, ?_⟩
    · rw [mem_pairIndices_iff]
      rintro ⟨p, hp, h⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨y, hy, rfl⟩
      have hne : a ≠ y := fun heq => hxs.1 (heq ▸ hy)
      have hs := hsep a List.mem_cons_self y (List.mem_cons_of_mem a hy) hne
      rcases h with h1 | h2
      · exact hs.1 h1
      · exact hs.2.1 h2
    · rw [mem_pairIndices_iff]
      rintro ⟨p, hp, h⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨y, hy, rfl⟩
      have hne : a ≠ y := fun heq => hxs.1 (heq ▸ hy)
      have hs := hsep a List.mem_cons_self y (List.mem_cons_of_mem a hy) hne
      rcases h with h1 | h2
      · exact hs.2.2.1 h1
      · exact hs.2.2.2 h2
    · exact ih hxs.2
        (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
        (fun x hx y hy => hsep x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))

private theorem ePairProd_apply {M : ℕ} (q : ℝ) (L : List (Fin M × Fin M))
    (hnodup : (pairIndices L).Nodup) (w' w : SpinBasis M) :
    ePairProd M q L w' w =
      if ∀ j : Fin M, j ∉ pairIndices L → w' j = w j then
        (L.map (fun p => psiVec q (w' p.1) (w' p.2))).prod *
        (L.map (fun p => psiVec q (w p.1) (w p.2))).prod
      else 0 := by
  induction L generalizing w' w with
  | nil =>
    simp only [ePairProd, pairIndices, List.not_mem_nil, not_false_eq_true, forall_true_left,
      List.map_nil, List.prod_nil, mul_one, Matrix.one_apply]
    by_cases h : w' = w
    · subst h; simp
    · have hne : ¬ (∀ j : Fin M, w' j = w j) := fun hall => h (funext hall)
      simp [h, hne]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [pairIndices, List.nodup_cons, List.mem_cons, not_or] at hnodup
    rcases hnodup with ⟨⟨hab, ha_rest⟩, hb_rest, hrest_nodup⟩
    simp only [ePairProd, dite_eq_left hab, Matrix.mul_apply]
    let u0 : SpinBasis M := fun j => if j = a ∨ j = b then w j else w' j
    have hterm :
        ∀ u : SpinBasis M,
          ePair M q a b hab w' u * ePairProd M q rest u w =
            if u = u0 then
              if ∀ j : Fin M, j ∉ a :: b :: pairIndices rest → w' j = w j then
                (psiVec q (w' a) (w' b) * psiVec q (w a) (w b)) *
                  ((rest.map (fun p => psiVec q (w' p.1) (w' p.2))).prod *
                   (rest.map (fun p => psiVec q (w p.1) (w p.2))).prod)
              else 0
            else 0 := by
      intro u
      rw [ih hrest_nodup u w]
      unfold ePair twoSiteOp
      simp only [Matrix.of_apply]
      by_cases hu : u = u0
      · subst hu
        rw [ite_eq_left rfl]
        have he1 : ∀ k : Fin M, k ≠ a → k ≠ b → w' k = u0 k := by
          intro k hka hkb; simp [u0, hka, hkb]
        rw [ite_eq_left he1]
        have hua : u0 a = w a := by simp [u0]
        have hub : u0 b = w b := by simp [u0]
        rw [hua, hub]
        have hcond_iff :
            (∀ j : Fin M, j ∉ pairIndices rest → u0 j = w j) ↔
              (∀ j : Fin M, j ∉ a :: b :: pairIndices rest → w' j = w j) := by
          constructor
          · intro h j hj
            simp only [List.mem_cons, not_or] at hj
            have h1 := h j hj.2.2
            simpa [u0, hj.1, hj.2.1] using h1
          · intro h j hj
            by_cases hjab : j = a ∨ j = b
            · simp [u0, hjab]
            · push Not at hjab
              simp only [u0, hjab.1, hjab.2, or_self, ↓reduceIte]
              exact h j (by simp [hjab.1, hjab.2, hj])
        by_cases hc : ∀ j : Fin M, j ∉ a :: b :: pairIndices rest → w' j = w j
        · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc]
          have hmap : rest.map (fun p => psiVec q (u0 p.1) (u0 p.2)) =
              rest.map (fun p => psiVec q (w' p.1) (w' p.2)) := by
            apply List.map_congr_left
            intro q0 hq0
            have hq1_mem : q0.1 ∈ pairIndices rest :=
              (mem_pairIndices_iff rest q0.1).mpr ⟨q0, hq0, Or.inl rfl⟩
            have hq2_mem : q0.2 ∈ pairIndices rest :=
              (mem_pairIndices_iff rest q0.2).mpr ⟨q0, hq0, Or.inr rfl⟩
            have hq1a : q0.1 ≠ a := fun h => ha_rest (h ▸ hq1_mem)
            have hq1b : q0.1 ≠ b := fun h => hb_rest (h ▸ hq1_mem)
            have hq2a : q0.2 ≠ a := fun h => ha_rest (h ▸ hq2_mem)
            have hq2b : q0.2 ≠ b := fun h => hb_rest (h ▸ hq2_mem)
            simp [u0, hq1a, hq1b, hq2a, hq2b]
          rw [hmap]
        · rw [ite_eq_right (mt hcond_iff.mp hc), ite_eq_right hc, mul_zero]
      · rw [ite_eq_right hu]
        by_cases h1 : ∀ k : Fin M, k ≠ a → k ≠ b → w' k = u k
        · by_cases h2 : ∀ j : Fin M, j ∉ pairIndices rest → u j = w j
          · exfalso
            apply hu
            ext j
            by_cases hjab : j = a ∨ j = b
            · simp only [u0, hjab, ↓reduceIte]
              rcases hjab with hja | hjb
              · subst hja; exact h2 j ha_rest
              · subst hjb; exact h2 j hb_rest
            · push Not at hjab
              simp only [u0, hjab.1, hjab.2, or_self, ↓reduceIte]
              exact (h1 j hjab.1 hjab.2).symm
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, pairIndices, List.map_cons, List.prod_cons]
    split_ifs <;> ring

/-- Agreement of two `2 * l`-qubit bitstrings outside the inner `2 * r` slots `{l - r, ..., l + r - 1}`. -/
def outerAgree (l r : ℕ) (w' w : SpinBasis (2 * l)) : Prop :=
  ∀ j : Fin (2 * l), j.val < l - r ∨ l + r ≤ j.val → w' j = w j

instance instDecidableOuterAgree (l r : ℕ) (w' w : SpinBasis (2 * l)) :
    Decidable (outerAgree l r w' w) := by
  unfold outerAgree
  infer_instance

/-- Adjacent-pair product `χ_r(w) = ∏_{k : Fin r} ψ(w_{l - r + 2k}, w_{l - r + 2k + 1})`. -/
noncomputable def chiWeight (l r : ℕ) (q : ℝ) (w : SpinBasis (2 * l)) : ℝ :=
  if hrl : r ≤ l then
    ∏ k : Fin r,
      psiVec q (w ⟨l - r + 2 * k.val, by omega⟩) (w ⟨l - r + 2 * k.val + 1, by omega⟩)
  else 1

/-- Nested-arch product `Ψ_r(w) = ∏_{t : Fin r} ψ(w_{l - 1 - t}, w_{l + t})`. -/
noncomputable def psiNestedWeight (l r : ℕ) (q : ℝ) (w : SpinBasis (2 * l)) : ℝ :=
  if hrl : r ≤ l then
    ∏ t : Fin r,
      psiVec q (w ⟨l - 1 - t.val, by omega⟩) (w ⟨l + t.val, by omega⟩)
  else 1

private theorem list_prod_map_finRange {α : Type*} [CommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).prod = ∏ k : Fin n, f k := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have htoFinset : (List.finRange n).toFinset = Finset.univ := by
    ext k; simp
  rw [← htoFinset, List.prod_toFinset _ hnodup]

private theorem layerA_apply (l d : ℕ) (hdl : d < l) (q : ℝ) (w' w : SpinBasis (2 * l)) :
    layerA l q d w' w =
      if outerAgree l (d + 1) w' w then
        chiWeight l (d + 1) q w' * chiWeight l (d + 1) q w
      else 0 := by
  let f : Fin (d + 1) → Fin (2 * l) × Fin (2 * l) := fun k =>
    (⟨l - 1 - d + 2 * k.val, by omega⟩, ⟨l - 1 - d + 2 * k.val + 1, by omega⟩)
  let L : List (Fin (2 * l) × Fin (2 * l)) := (List.finRange (d + 1)).map f
  have hLayer : layerA l q d = ePairProd (2 * l) q L := by
    unfold layerA
    rw [dite_eq_left hdl]
    have hgen : ∀ xs : List (Fin (d + 1)),
        xs.foldr (fun k acc => eOp (2 * l) q ⟨l - 1 - d + 2 * k.val, by omega⟩ * acc) 1 =
          ePairProd (2 * l) q (xs.map f) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons k tl ih =>
        simp only [List.foldr_cons, List.map_cons, ePairProd, f]
        have hne : (⟨l - 1 - d + 2 * k.val, by omega⟩ : Fin (2 * l)) ≠
            ⟨l - 1 - d + 2 * k.val + 1, by omega⟩ := by simp [Fin.ext_iff]
        rw [dite_eq_left hne, ih]
        congr 1
    exact hgen (List.finRange (d + 1))
  have hmem : ∀ j : Fin (2 * l),
      j ∈ pairIndices L ↔ l - (d + 1) ≤ j.val ∧ j.val < l + (d + 1) := by
    intro j
    rw [mem_pairIndices_iff]
    constructor
    · rintro ⟨p, hp, h⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨k, _, rfl⟩
      rcases h with rfl | rfl <;> (dsimp [f]; omega)
    · intro ⟨hlo, hhi⟩
      refine ⟨f ⟨(j.val - (l - 1 - d)) / 2, by omega⟩,
        List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩, ?_⟩
      by_cases heven : (j.val - (l - 1 - d)) % 2 = 0
      · left; ext; dsimp [f]; omega
      · right; ext; dsimp [f]; omega
  have hnodup : (pairIndices L).Nodup := by
    apply pairIndices_map_nodup (List.finRange (d + 1)) f (List.nodup_finRange (d + 1))
    · intro k _; simp [f, Fin.ext_iff]
    · intro x _ y _ hxy
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [f, ne_eq, Fin.ext_iff]; omega)
  rw [hLayer, ePairProd_apply q L hnodup w' w]
  have hcond : (∀ j : Fin (2 * l), j ∉ pairIndices L → w' j = w j) ↔ outerAgree l (d + 1) w' w := by
    unfold outerAgree
    constructor
    · intro h j hj; apply h j; rw [hmem]; omega
    · intro h j hj; apply h j; rw [hmem] at hj; omega
  have hprod : ∀ u : SpinBasis (2 * l),
      (L.map (fun p => psiVec q (u p.1) (u p.2))).prod = chiWeight l (d + 1) q u := by
    intro u
    unfold chiWeight
    rw [dite_eq_left (by omega : d + 1 ≤ l)]
    simp only [L, List.map_map, Function.comp_def, list_prod_map_finRange]
    apply Finset.prod_congr rfl
    intro k _
    congr 1 <;> (congr 1; ext; dsimp [f]; omega)
  rw [hprod w', hprod w]
  by_cases h : outerAgree l (d + 1) w' w
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

private theorem nestedArchOp_apply (l r : ℕ) (hrl : r ≤ l) (q : ℝ) (w' w : SpinBasis (2 * l)) :
    nestedArchOp l r q w' w =
      if outerAgree l r w' w then
        psiNestedWeight l r q w' * psiNestedWeight l r q w
      else 0 := by
  let f : Fin r → Fin (2 * l) × Fin (2 * l) := fun t =>
    (⟨l - 1 - t.val, by omega⟩, ⟨l + t.val, by omega⟩)
  let L : List (Fin (2 * l) × Fin (2 * l)) := (List.finRange r).map f
  have hNested : nestedArchOp l r q = ePairProd (2 * l) q L := by
    unfold nestedArchOp
    rw [dite_eq_left hrl]
    have hgen : ∀ xs : List (Fin r),
        xs.foldr (fun t acc =>
          ePair (2 * l) q ⟨l - 1 - t.val, by omega⟩ ⟨l + t.val, by omega⟩
            (by simp [Fin.ext_iff]; omega) * acc) 1 =
          ePairProd (2 * l) q (xs.map f) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons t tl ih =>
        simp only [List.foldr_cons, List.map_cons, ePairProd, f]
        have hne : (⟨l - 1 - t.val, by omega⟩ : Fin (2 * l)) ≠ ⟨l + t.val, by omega⟩ := by
          simp [Fin.ext_iff]; omega
        rw [dite_eq_left hne, ih]
    exact hgen (List.finRange r)
  have hmem : ∀ j : Fin (2 * l), j ∈ pairIndices L ↔ l - r ≤ j.val ∧ j.val < l + r := by
    intro j
    rw [mem_pairIndices_iff]
    constructor
    · rintro ⟨p, hp, h⟩
      rw [List.mem_map] at hp
      rcases hp with ⟨t, _, rfl⟩
      rcases h with rfl | rfl <;> (dsimp [f]; omega)
    · intro ⟨hlo, hhi⟩
      by_cases hlt : j.val < l
      · refine ⟨f ⟨l - 1 - j.val, by omega⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
          Or.inl (by ext; dsimp [f]; omega)⟩
      · refine ⟨f ⟨j.val - l, by omega⟩, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
          Or.inr (by ext; dsimp [f]; omega)⟩
  have hnodup : (pairIndices L).Nodup := by
    apply pairIndices_map_nodup (List.finRange r) f (List.nodup_finRange r)
    · intro t _; simp only [f, ne_eq, Fin.ext_iff]; omega
    · intro x _ y _ hxy
      have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [f, ne_eq, Fin.ext_iff]; omega)
  rw [hNested, ePairProd_apply q L hnodup w' w]
  have hcond : (∀ j : Fin (2 * l), j ∉ pairIndices L → w' j = w j) ↔ outerAgree l r w' w := by
    unfold outerAgree
    constructor
    · intro h j hj; apply h j; rw [hmem]; omega
    · intro h j hj; apply h j; rw [hmem] at hj; omega
  have hprod : ∀ u : SpinBasis (2 * l),
      (L.map (fun p => psiVec q (u p.1) (u p.2))).prod = psiNestedWeight l r q u := by
    intro u
    unfold psiNestedWeight
    rw [dite_eq_left hrl]
    simp only [L, List.map_map, Function.comp_def, list_prod_map_finRange, f]
  rw [hprod w', hprod w]
  by_cases h : outerAgree l r w' w
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hcond.mp h), ite_eq_right h]

/-- The 2x2 matrix `P(a, b) = psiVec q a b` satisfies `P^2 = -I` for `q > 0`. -/
private noncomputable def psiMat (q : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of (psiVec q)

private theorem psiMat_sq {q : ℝ} (hq : 0 < q) : psiMat q * psiMat q = -1 := by
  have hsq : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, psiMat, psiVec, inv_mul_cancel₀ hsq, mul_inv_cancel₀ hsq]

private theorem psiMat_pow_odd {q : ℝ} (hq : 0 < q) (m : ℕ) :
    psiMat q ^ (2 * m + 1) = (-1 : ℝ) ^ m • psiMat q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hexp, pow_add, ih, pow_two, psiMat_sq hq, smul_mul_assoc, mul_neg, mul_one,
      ← neg_one_smul ℝ (psiMat q), smul_smul, pow_succ', mul_comm]

/-- Chain contraction identity: summing `∏_{j : Fin (2m + 1)} psiVec q (v j) (v (j+1))`
over the `2m` interior bits `v_1, ..., v_{2m}` equals `(-1)^m * psiVec q a b`. -/
private theorem psi_chain_sum {q : ℝ} (hq : 0 < q) (m : ℕ) (a b : Bool) :
    ∑ u : Fin (2 * m) → Bool,
        (∏ j : Fin (2 * m + 1),
          psiVec q
            (if h0 : j.val = 0 then a else u ⟨j.val - 1, by omega⟩)
            (if h1 : j.val = 2 * m then b else u ⟨j.val, by omega⟩)) =
      (-1 : ℝ) ^ m * psiVec q a b := by
  have hpow : ∀ (n : ℕ) (a b : Bool),
      ∑ u : Fin n → Bool,
          (∏ j : Fin (n + 1),
            psiVec q
              (if h0 : j.val = 0 then a else u ⟨j.val - 1, by omega⟩)
              (if h1 : j.val = n then b else u ⟨j.val, by omega⟩)) =
        (psiMat q ^ (n + 1)) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      simp [psiMat]
    | succ n ih =>
      intro a b
      let e : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool :=
        { toFun := fun u => (fun k => u ⟨k.val, by omega⟩, u ⟨n, Nat.lt_succ_self n⟩)
          invFun := fun p k => if h : k.val < n then p.1 ⟨k.val, h⟩ else p.2
          left_inv := fun u => by
            ext k
            dsimp
            split_ifs with h
            · rfl
            · congr 1; ext; dsimp; omega
          right_inv := fun p => by
            apply Prod.ext
            · ext k; simp [k.isLt]
            · simp }
      rw [Fintype.sum_equiv e _ (fun p =>
        (∏ j : Fin (n + 1),
          psiVec q
            (if h0 : j.val = 0 then a else p.1 ⟨j.val - 1, by omega⟩)
            (if h1 : j.val = n then p.2 else p.1 ⟨j.val, by omega⟩)) *
        psiVec q p.2 b)]
      · rw [Fintype.sum_prod_type_right, pow_succ, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro c _
        dsimp only
        rw [← Finset.sum_mul, ih a c]
        rfl
      · intro u
        rw [Fin.prod_univ_castSucc]
        congr 1
        · apply Finset.prod_congr rfl
          intro j _
          have hne : j.val ≠ n + 1 := by omega
          simp only [Fin.val_castSucc, dite_eq_right hne]
          by_cases hj0 : j.val = 0
          · rw [dite_eq_left hj0, dite_eq_left hj0]
            by_cases hjn : j.val = n
            · rw [dite_eq_left hjn]; simp [e, hjn]
            · rw [dite_eq_right hjn]; simp [e]
          · rw [dite_eq_right hj0, dite_eq_right hj0]
            by_cases hjn : j.val = n
            · rw [dite_eq_left hjn]; simp [e, hjn]
            · rw [dite_eq_right hjn]; simp [e]
        · simp [e]
  rw [hpow (2 * m) a b, psiMat_pow_odd hq m]
  rfl

/-- Single layer contraction `A_{r - 2}` applied to the `r`-pair ket `χ_r` (Prop. 2.2 proof). -/
private theorem layerA_mul_chi_step (l r : ℕ) (hr2 : 2 ≤ r) (hrl : r ≤ l) {q : ℝ} (hq : 0 < q)
    (w' w : SpinBasis (2 * l)) :
    ∑ u : SpinBasis (2 * l),
        layerA l q (r - 2) w' u *
          (if outerAgree l r u w then chiWeight l r q u else 0) =
      if outerAgree l r w' w then
        (-1 : ℝ) ^ (r - 1) *
          psiVec q (w' ⟨l - r, by omega⟩) (w' ⟨l + r - 1, by omega⟩) *
          chiWeight l (r - 1) q w'
      else 0 := by
  have hdl : r - 2 < l := by omega
  have hr1 : r - 2 + 1 = r - 1 := by omega
  by_cases hwo : outerAgree l r w' w
  · rw [ite_eq_left hwo]
    let buildU (v : Fin (2 * (r - 1)) → Bool) : SpinBasis (2 * l) :=
      fun j =>
        if h : l - (r - 1) ≤ j.val ∧ j.val < l + (r - 1) then
          v ⟨j.val - (l - (r - 1)), by omega⟩
        else w' j
    have hsum_restrict :
        ∑ u : SpinBasis (2 * l),
            layerA l q (r - 2) w' u *
              (if outerAgree l r u w then chiWeight l r q u else 0) =
          ∑ v : Fin (2 * (r - 1)) → Bool,
            chiWeight l (r - 1) q w' *
              (chiWeight l (r - 1) q (buildU v) * chiWeight l r q (buildU v)) := by
      have hsupp : ∀ u : SpinBasis (2 * l),
          layerA l q (r - 2) w' u * (if outerAgree l r u w then chiWeight l r q u else 0) =
            if outerAgree l (r - 1) w' u then
              chiWeight l (r - 1) q w' * (chiWeight l (r - 1) q u * chiWeight l r q u)
            else 0 := by
        intro u
        rw [layerA_apply l (r - 2) hdl q w' u, hr1]
        split_ifs with h1 h2
        · ring
        · exfalso; apply h2
          intro j hj
          have hj' : j.val < l - (r - 1) ∨ l + (r - 1) ≤ j.val := by omega
          rw [← h1 j hj', hwo j hj]
        · ring
        · ring
      simp_rw [hsupp]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => fun k : Fin (2 * (r - 1)) => u ⟨l - (r - 1) + k.val, by omega⟩)
        (by intro u _; exact Finset.mem_univ _)
        (by
          intro u1 hu1 u2 hu2 heq
          have h1 : outerAgree l (r - 1) w' u1 := (Finset.mem_filter.mp hu1).2
          have h2 : outerAgree l (r - 1) w' u2 := (Finset.mem_filter.mp hu2).2
          ext j
          by_cases hj : l - (r - 1) ≤ j.val ∧ j.val < l + (r - 1)
          · have h := congrFun heq ⟨j.val - (l - (r - 1)), by omega⟩
            dsimp at h
            have hidx : (⟨l - (r - 1) + (j.val - (l - (r - 1))), by omega⟩ : Fin (2 * l)) = j := by
              ext; dsimp; omega
            rw [hidx] at h
            exact h
          · have hj' : j.val < l - (r - 1) ∨ l + (r - 1) ≤ j.val := by omega
            rw [← h1 j hj', h2 j hj'])
        (by
          intro v _
          refine ⟨buildU v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro j hj
            dsimp only [buildU]
            rw [dite_eq_right (by omega)]
          · ext k
            dsimp only [buildU]
            have hk : l - (r - 1) ≤ l - (r - 1) + k.val ∧ l - (r - 1) + k.val < l + (r - 1) := by
              omega
            rw [dite_eq_left hk]
            congr 1; ext; dsimp; omega)
        (by
          intro u hu
          have h1 : outerAgree l (r - 1) w' u := (Finset.mem_filter.mp hu).2
          have hbu : buildU (fun k : Fin (2 * (r - 1)) => u ⟨l - (r - 1) + k.val, by omega⟩) = u := by
            ext j
            dsimp only [buildU]
            split_ifs with hj
            · congr 1; ext; dsimp; omega
            · exact h1 j (by omega)
          rw [hbu])
    rw [hsum_restrict, ← Finset.mul_sum]
    have hchain_eq :
        ∀ v : Fin (2 * (r - 1)) → Bool,
          chiWeight l (r - 1) q (buildU v) * chiWeight l r q (buildU v) =
            ∏ j : Fin (2 * (r - 1) + 1),
              psiVec q
                (if h0 : j.val = 0 then w' ⟨l - r, by omega⟩ else v ⟨j.val - 1, by omega⟩)
                (if h1 : j.val = 2 * (r - 1) then w' ⟨l + r - 1, by omega⟩ else v ⟨j.val, by omega⟩) := by
      intro v
      unfold chiWeight
      rw [dite_eq_left (by omega : r - 1 ≤ l), dite_eq_left hrl]
      -- Split product over Fin (2 * (r - 1) + 1) into odd and even indices via Finset.prod_filter_mul_prod_filter_not
      let F : Fin (2 * (r - 1) + 1) → ℝ := fun j =>
        psiVec q
          (if h0 : j.val = 0 then w' ⟨l - r, by omega⟩ else v ⟨j.val - 1, by omega⟩)
          (if h1 : j.val = 2 * (r - 1) then w' ⟨l + r - 1, by omega⟩ else v ⟨j.val, by omega⟩)
      have hsplit : ∏ j : Fin (2 * (r - 1) + 1), F j =
          (∏ k : Fin (r - 1), F ⟨2 * k.val + 1, by omega⟩) *
          (∏ k : Fin r, F ⟨2 * k.val, by omega⟩) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (2 * (r - 1) + 1)))
          (fun j => j.val % 2 = 1)]
        congr 1
        · refine Finset.prod_bij
            (fun j hj => (⟨j.val / 2, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (r - 1)))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 hj1 j2 hj2 h
            have h1 : j1.val % 2 = 1 := (Finset.mem_filter.mp hj1).2
            have h2 : j2.val % 2 = 1 := (Finset.mem_filter.mp hj2).2
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨2 * k.val + 1, by omega⟩, ?_, by ext; dsimp; omega⟩
            simp [Finset.mem_filter]
          · intro j hj
            have h1 : j.val % 2 = 1 := (Finset.mem_filter.mp hj).2
            congr 1; ext; dsimp; omega
        · refine Finset.prod_bij (fun j _ => (⟨j.val / 2, by omega⟩ : Fin r)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 hj1 j2 hj2 h
            have h1 : j1.val % 2 ≠ 1 := (Finset.mem_filter.mp hj1).2
            have h2 : j2.val % 2 ≠ 1 := (Finset.mem_filter.mp hj2).2
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨2 * k.val, by omega⟩, ?_, by ext; dsimp; omega⟩
            simp [Finset.mem_filter]
          · intro j hj
            have h1 : j.val % 2 ≠ 1 := (Finset.mem_filter.mp hj).2
            congr 1; ext; dsimp; omega
      change _ = ∏ j : Fin (2 * (r - 1) + 1), F j
      rw [hsplit]
      congr 1
      · apply Finset.prod_congr rfl
        intro k _
        dsimp only [F, buildU]
        have hne0 : 2 * k.val + 1 ≠ 0 := by omega
        have hne2 : 2 * k.val + 1 ≠ 2 * (r - 1) := by omega
        rw [dite_eq_right hne0, dite_eq_right hne2]
        have hc1 : l - (r - 1) ≤ l - (r - 1) + 2 * k.val ∧ l - (r - 1) + 2 * k.val < l + (r - 1) := by omega
        have hc2 : l - (r - 1) ≤ l - (r - 1) + 2 * k.val + 1 ∧ l - (r - 1) + 2 * k.val + 1 < l + (r - 1) := by omega
        rw [dite_eq_left hc1, dite_eq_left hc2]
        congr 1 <;> (congr 1; ext; dsimp; omega)
      · apply Finset.prod_congr rfl
        intro k _
        dsimp only [F, buildU]
        by_cases hk0 : k.val = 0
        · have h2k0 : 2 * k.val = 0 := by omega
          have hne : 2 * k.val ≠ 2 * (r - 1) := by omega
          rw [dite_eq_left h2k0, dite_eq_right hne]
          have hc1 : ¬ (l - (r - 1) ≤ l - r + 2 * k.val ∧ l - r + 2 * k.val < l + (r - 1)) := by omega
          have hc2 : l - (r - 1) ≤ l - r + 2 * k.val + 1 ∧ l - r + 2 * k.val + 1 < l + (r - 1) := by omega
          rw [dite_eq_right hc1, dite_eq_left hc2]
          congr 1
          · congr 1; ext; dsimp; omega
          · congr 1; ext; dsimp; omega
        · have hne0 : 2 * k.val ≠ 0 := by omega
          rw [dite_eq_right hne0]
          have hc1 : l - (r - 1) ≤ l - r + 2 * k.val ∧ l - r + 2 * k.val < l + (r - 1) := by omega
          rw [dite_eq_left hc1]
          by_cases hklast : k.val = r - 1
          · have h2kl : 2 * k.val = 2 * (r - 1) := by omega
            rw [dite_eq_left h2kl]
            have hc2 : ¬ (l - (r - 1) ≤ l - r + 2 * k.val + 1 ∧
                l - r + 2 * k.val + 1 < l + (r - 1)) := by omega
            rw [dite_eq_right hc2]
            congr 1
            · congr 1; ext; dsimp; omega
            · congr 1; ext; dsimp; omega
          · have hne2 : 2 * k.val ≠ 2 * (r - 1) := by omega
            rw [dite_eq_right hne2]
            have hc2 : l - (r - 1) ≤ l - r + 2 * k.val + 1 ∧ l - r + 2 * k.val + 1 < l + (r - 1) := by omega
            rw [dite_eq_left hc2]
            congr 1 <;> (congr 1; ext; dsimp; omega)
    simp_rw [hchain_eq]
    have hcs := psi_chain_sum hq (r - 1) (w' ⟨l - r, by omega⟩) (w' ⟨l + r - 1, by omega⟩)
    rw [hcs]
    ring
  · rw [ite_eq_right hwo]
    apply Finset.sum_eq_zero
    intro u _
    rw [layerA_apply l (r - 2) hdl q w' u, hr1]
    split_ifs with h1 h2
    · exfalso; apply hwo
      intro j hj
      have hj' : j.val < l - (r - 1) ∨ l + (r - 1) ≤ j.val := by omega
      rw [h1 j hj', h2 j hj]
    · simp
    · simp
    · simp

private theorem diamondHalf_mul_chi (l r : ℕ) (hr1 : 1 ≤ r) (hrl : r ≤ l) {q : ℝ} (hq : 0 < q)
    (w' w : SpinBasis (2 * l)) :
    ∑ u : SpinBasis (2 * l),
        diamondHalf l r q w' u *
          (if outerAgree l r u w then chiWeight l r q u else 0) =
      if outerAgree l r w' w then
        (-1 : ℝ) ^ (r.choose 2) * psiNestedWeight l r q w'
      else 0 := by
  induction r generalizing w' w with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [diamondHalf, Nat.sub_self, List.range_zero, List.foldr_nil, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hchoose : (1 : ℕ).choose 2 = 0 := by decide
      rw [hchoose, pow_zero, one_mul]
      split_ifs with h
      · unfold chiWeight psiNestedWeight
        rw [dite_eq_left hrl, dite_eq_left hrl]
        simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.val_zero, mul_zero, add_zero]
        congr 2; ext; dsimp; omega
      · rfl
    | succ m =>
      have hstep : diamondHalf l (m + 2) q = diamondHalf l (m + 1) q * layerA l q m := by
        unfold diamondHalf
        have hs1 : m + 2 - 1 = m + 1 := by omega
        have hs2 : m + 1 - 1 = m := by omega
        rw [hs1, hs2, List.range_succ]
        have hfold : ∀ (xs : List ℕ) (B : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ),
            (xs ++ [m]).foldr (fun d acc => layerA l q d * acc) B =
              xs.foldr (fun d acc => layerA l q d * acc) (layerA l q m * B) := by
          intro xs B
          induction xs with
          | nil => simp
          | cons d tl iht => simp [iht]
        have hfold_mul : ∀ (xs : List ℕ) (B : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ),
            xs.foldr (fun d acc => layerA l q d * acc) B =
              xs.foldr (fun d acc => layerA l q d * acc) 1 * B := by
          intro xs B
          induction xs with
          | nil => simp
          | cons d tl iht => simp [iht, Matrix.mul_assoc]
        rw [hfold, mul_one, hfold_mul]
      rw [hstep]
      have hassoc :
          ∑ u : SpinBasis (2 * l),
              (diamondHalf l (m + 1) q * layerA l q m) w' u *
                (if outerAgree l (m + 2) u w then chiWeight l (m + 2) q u else 0) =
            ∑ v : SpinBasis (2 * l),
              diamondHalf l (m + 1) q w' v *
                (∑ u : SpinBasis (2 * l),
                  layerA l q m v u *
                    (if outerAgree l (m + 2) u w then chiWeight l (m + 2) q u else 0)) := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        ring
      rw [hassoc]
      have hlayer_step : ∀ v : SpinBasis (2 * l),
          ∑ u : SpinBasis (2 * l),
              layerA l q m v u *
                (if outerAgree l (m + 2) u w then chiWeight l (m + 2) q u else 0) =
            if outerAgree l (m + 2) v w then
              (-1 : ℝ) ^ (m + 1) *
                psiVec q (v ⟨l - (m + 2), by omega⟩) (v ⟨l + (m + 2) - 1, by omega⟩) *
                chiWeight l (m + 1) q v
            else 0 := by
        intro v
        have h := layerA_mul_chi_step l (m + 2) (by omega) hrl hq v w
        simpa [Nat.add_sub_cancel] using h
      simp_rw [hlayer_step]
      have hhalf_outer : ∀ x y : SpinBasis (2 * l),
          diamondHalf l (m + 1) q x y ≠ 0 → outerAgree l (m + 1) x y := by
        intro x y hne
        have hgen : ∀ (xs : List ℕ) (hxs : ∀ d ∈ xs, d < m) (x y : SpinBasis (2 * l)),
            (xs.foldr (fun d acc => layerA l q d * acc)
              (1 : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ)) x y ≠ 0 →
              outerAgree l (m + 1) x y := by
          intro xs hxs
          induction xs with
          | nil =>
            intro x y hne
            simp only [List.foldr_nil, Matrix.one_apply] at hne
            have hxy : x = y := by by_contra h; exact hne (ite_eq_right h)
            subst hxy; intro j _; rfl
          | cons d tl iht =>
            intro x y hne
            have hdm : d < m := hxs d List.mem_cons_self
            have htl : ∀ d' ∈ tl, d' < m := fun d' hd' => hxs d' (List.mem_cons_of_mem d hd')
            simp only [List.foldr_cons, Matrix.mul_apply] at hne
            obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            have hz1 : layerA l q d x z ≠ 0 := left_ne_zero_of_mul hz
            have hz2 : (tl.foldr (fun d acc => layerA l q d * acc)
                (1 : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ)) z y ≠ 0 :=
              right_ne_zero_of_mul hz
            rw [layerA_apply l d (by omega) q x z] at hz1
            have hxz : outerAgree l (d + 1) x z := by
              by_contra h; exact hz1 (ite_eq_right h)
            have hzy : outerAgree l (m + 1) z y := iht htl z y hz2
            intro j hj
            have hjd : j.val < l - (d + 1) ∨ l + (d + 1) ≤ j.val := by omega
            rw [hxz j hjd, hzy j hj]
        exact hgen (List.range m) (fun d hd => List.mem_range.mp hd) x y hne
      by_cases hwo : outerAgree l (m + 2) w' w
      · rw [ite_eq_left hwo]
        have hpull :
            ∑ v : SpinBasis (2 * l),
                diamondHalf l (m + 1) q w' v *
                  (if outerAgree l (m + 2) v w then
                    (-1 : ℝ) ^ (m + 1) *
                      psiVec q (v ⟨l - (m + 2), by omega⟩) (v ⟨l + (m + 2) - 1, by omega⟩) *
                      chiWeight l (m + 1) q v
                  else 0) =
              (-1 : ℝ) ^ (m + 1) *
                psiVec q (w' ⟨l - (m + 2), by omega⟩) (w' ⟨l + (m + 2) - 1, by omega⟩) *
                ∑ v : SpinBasis (2 * l),
                  diamondHalf l (m + 1) q w' v *
                    (if outerAgree l (m + 1) v w' then chiWeight l (m + 1) q v else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hdv : diamondHalf l (m + 1) q w' v = 0
          · simp [hdv]
          · have hov : outerAgree l (m + 1) w' v := hhalf_outer w' v hdv
            have hov' : outerAgree l (m + 1) v w' := fun j hj => (hov j hj).symm
            have hov2 : outerAgree l (m + 2) v w := fun j hj => by
              have hj' : j.val < l - (m + 1) ∨ l + (m + 1) ≤ j.val := by omega
              rw [hov' j hj', hwo j hj]
            have hb1 : v ⟨l - (m + 2), by omega⟩ = w' ⟨l - (m + 2), by omega⟩ :=
              hov' ⟨l - (m + 2), by omega⟩ (Or.inl (by dsimp; omega))
            have hb2 : v ⟨l + (m + 2) - 1, by omega⟩ = w' ⟨l + (m + 2) - 1, by omega⟩ :=
              hov' ⟨l + (m + 2) - 1, by omega⟩ (Or.inr (by dsimp; omega))
            rw [ite_eq_left hov2, ite_eq_left hov', hb1, hb2]
            ring
        have hrefl : outerAgree l (m + 1) w' w' := fun _ _ => rfl
        rw [hpull, ih (by omega) (by omega) w' w', ite_eq_left hrefl]
        have hchoose : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        have hpsi : psiNestedWeight l (m + 2) q w' =
            psiNestedWeight l (m + 1) q w' *
              psiVec q (w' ⟨l - (m + 2), by omega⟩) (w' ⟨l + (m + 2) - 1, by omega⟩) := by
          unfold psiNestedWeight
          rw [dite_eq_left hrl, dite_eq_left (by omega : m + 1 ≤ l), Fin.prod_univ_castSucc]
          congr 2
          congr 1; ext; dsimp; omega
        rw [hchoose, pow_add, hpsi]
        ring
      · rw [ite_eq_right hwo]
        apply Finset.sum_eq_zero
        intro v _
        by_cases hdv : diamondHalf l (m + 1) q w' v = 0
        · simp [hdv]
        · have hov : outerAgree l (m + 1) w' v := hhalf_outer w' v hdv
          have hnot : ¬ outerAgree l (m + 2) v w := by
            intro hvw
            apply hwo
            intro j hj
            have hj' : j.val < l - (m + 1) ∨ l + (m + 1) ≤ j.val := by omega
            rw [hov j hj', hvw j hj]
          rw [ite_eq_right hnot, mul_zero]

private theorem layerA_transpose (l d : ℕ) (q : ℝ) : (layerA l q d)ᵀ = layerA l q d := by
  by_cases hdl : d < l
  · ext w' w
    rw [Matrix.transpose_apply, layerA_apply l d hdl q w w', layerA_apply l d hdl q w' w]
    have hsymm : outerAgree l (d + 1) w w' ↔ outerAgree l (d + 1) w' w :=
      ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
    by_cases h : outerAgree l (d + 1) w' w
    · rw [ite_eq_left (hsymm.mpr h), ite_eq_left h, mul_comm]
    · rw [ite_eq_right (mt hsymm.mp h), ite_eq_right h]
  · unfold layerA
    rw [dite_eq_right hdl, Matrix.transpose_one]

private theorem diamondHalf_transpose (l r : ℕ) (q : ℝ) :
    (diamondHalf l r q)ᵀ = diamondHalfRev l r q := by
  unfold diamondHalf diamondHalfRev
  have hcomm_right : ∀ (ys : List ℕ) (C D : Matrix (SpinBasis (2 * l)) (SpinBasis (2 * l)) ℝ),
      ys.foldl (fun acc x => layerA l q x * acc) (C * D) =
        ys.foldl (fun acc x => layerA l q x * acc) C * D := by
    intro ys
    induction ys with
    | nil => intro C D; rfl
    | cons y tl ih =>
      intro C D
      simp only [List.foldl_cons, ← Matrix.mul_assoc]
      exact ih (layerA l q y * C) D
  have hgen : ∀ xs : List ℕ,
      (xs.foldr (fun d acc => layerA l q d * acc) 1)ᵀ =
        xs.foldl (fun acc d => layerA l q d * acc) 1 := by
    intro xs
    induction xs with
    | nil => simp
    | cons d tl ih =>
      simp only [List.foldr_cons, Matrix.transpose_mul, layerA_transpose, List.foldl_cons, ih]
      have h := hcomm_right tl 1 (layerA l q d)
      simpa using h.symm
  exact hgen (List.range (r - 1))

/-- Proposition 2.2 (Diamond-to-nested-arch operator identity): for all `l ≥ 1`, `1 ≤ r ≤ l`,
and `q > 0`, the `r^2`-generator diamond word `D_r` equals the `r`-fold nested-arch product
`∏_{t=1}^r e_{(l - t + 1, l + t)}` on all of `(ℝ^2)^{⊗ 2l}`. -/
theorem prop2_2_diamond_nested (l r : ℕ) (hl : 1 ≤ l) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (q : ℝ) (hq : 0 < q) :
    diamondOp l r q = nestedArchOp l r q := by
  have _ := hl
  unfold diamondOp
  rw [ite_eq_right (by omega : r ≠ 0), ← diamondHalf_transpose]
  ext w' w
  rw [nestedArchOp_apply l r hrl q w' w]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hrsub : r - 1 < l := by omega
  have hradd : r - 1 + 1 = r := by omega
  have hstep1 :
      ∑ u2 : SpinBasis (2 * l),
          (∑ u1 : SpinBasis (2 * l), diamondHalf l r q w' u1 * layerA l q (r - 1) u1 u2) *
            diamondHalf l r q w u2 =
        ∑ u2 : SpinBasis (2 * l),
          (if outerAgree l r w' u2 then
            (-1 : ℝ) ^ (r.choose 2) * psiNestedWeight l r q w' * chiWeight l r q u2
          else 0) * diamondHalf l r q w u2 := by
    apply Finset.sum_congr rfl
    intro u2 _
    congr 1
    have hinner :
        ∑ u1 : SpinBasis (2 * l), diamondHalf l r q w' u1 * layerA l q (r - 1) u1 u2 =
          (∑ u1 : SpinBasis (2 * l),
            diamondHalf l r q w' u1 *
              (if outerAgree l r u1 u2 then chiWeight l r q u1 else 0)) *
            chiWeight l r q u2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u1 _
      rw [layerA_apply l (r - 1) hrsub q u1 u2, hradd]
      split_ifs <;> ring
    rw [hinner, diamondHalf_mul_chi l r hr1 hrl hq w' u2]
    split_ifs <;> ring
  rw [hstep1]
  have hstep2 :
      ∑ u2 : SpinBasis (2 * l),
          (if outerAgree l r w' u2 then
            (-1 : ℝ) ^ (r.choose 2) * psiNestedWeight l r q w' * chiWeight l r q u2
          else 0) * diamondHalf l r q w u2 =
        (-1 : ℝ) ^ (r.choose 2) * psiNestedWeight l r q w' *
          ∑ u2 : SpinBasis (2 * l),
            diamondHalf l r q w u2 *
              (if outerAgree l r u2 w' then chiWeight l r q u2 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u2 _
    have hsymm : outerAgree l r w' u2 ↔ outerAgree l r u2 w' :=
      ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
    by_cases h : outerAgree l r w' u2
    · rw [ite_eq_left h, ite_eq_left (hsymm.mp h)]; ring
    · rw [ite_eq_right h, ite_eq_right (mt hsymm.mpr h)]; ring
  rw [hstep2, diamondHalf_mul_chi l r hr1 hrl hq w w']
  have hsymm : outerAgree l r w w' ↔ outerAgree l r w' w :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : outerAgree l r w' w
  · rw [ite_eq_left (hsymm.mpr h), ite_eq_left h]
    have hsq : (-1 : ℝ) ^ (r.choose 2) * (-1 : ℝ) ^ (r.choose 2) = 1 := by
      rw [← mul_pow]; simp
    calc
      (-1 : ℝ) ^ (r.choose 2) * psiNestedWeight l r q w' *
          ((-1 : ℝ) ^ (r.choose 2) * psiNestedWeight l r q w)
          = ((-1 : ℝ) ^ (r.choose 2) * (-1 : ℝ) ^ (r.choose 2)) *
              (psiNestedWeight l r q w' * psiNestedWeight l r q w) := by ring
      _ = psiNestedWeight l r q w' * psiNestedWeight l r q w := by rw [hsq, one_mul]
  · rw [ite_eq_right (mt hsymm.mp h), ite_eq_right h, mul_zero]

/-! ### Proposition 2.3: Exact Closed-Form Matrix Elements and Zero Column Sums -/

/-- Four-block splitting `SpinBasis (2 * l) ≃ (O_L × O_R) × (I_r^L × I_r^R)`. -/
private def splitFour (l r : ℕ) (hrl : r ≤ l) :
    SpinBasis (2 * l) ≃
      (SpinBasis (l - r) × SpinBasis (l - r)) × (SpinBasis r × SpinBasis r) where
  toFun w :=
    ((fun k => w ⟨k.val, by omega⟩, fun k => w ⟨l + r + k.val, by omega⟩),
     (fun k => w ⟨l - r + k.val, by omega⟩, fun k => w ⟨l + k.val, by omega⟩))
  invFun p j :=
    if h1 : j.val < l - r then p.1.1 ⟨j.val, h1⟩
    else if h2 : j.val < l then p.2.1 ⟨j.val - (l - r), by omega⟩
    else if h3 : j.val < l + r then p.2.2 ⟨j.val - l, by omega⟩
    else p.1.2 ⟨j.val - (l + r), by omega⟩
  left_inv w := by
    ext j
    dsimp
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
    · congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨oL, oR⟩, ⟨iL, iR⟩⟩
    apply Prod.ext
    · apply Prod.ext
      · ext k; dsimp; rw [dite_eq_left k.isLt]
      · ext k; dsimp
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        congr 1; ext; dsimp; omega
    · apply Prod.ext
      · ext k; dsimp
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega
      · ext k; dsimp
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        congr 1; ext; dsimp; omega

/-- Complemented bit-reversal on `I_r`: pairs slot `l - 1 - t` (`iL (r - 1 - t)`) with slot `l + t` (`iR t`). -/
private def archDual {r : ℕ} (iL : SpinBasis r) : SpinBasis r :=
  fun t => !(iL ⟨r - 1 - t.val, by omega⟩)

private theorem hammingWeight_archDual {r : ℕ} (iL : SpinBasis r) :
    hammingWeight (archDual iL) = r - hammingWeight iL := by
  unfold hammingWeight archDual
  let revFin : Fin r ≃ Fin r :=
    { toFun := fun t => ⟨r - 1 - t.val, by omega⟩
      invFun := fun t => ⟨r - 1 - t.val, by omega⟩
      left_inv := fun t => by ext; dsimp; omega
      right_inv := fun t => by ext; dsimp; omega }
  have hcard :
      (Finset.univ.filter (fun t : Fin r => (!iL (revFin t)) = true)).card =
        (Finset.univ.filter (fun k : Fin r => iL k = false)).card := by
    refine Finset.card_bij (fun t _ => revFin t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at ht ⊢
      exact ht
    · intro t1 _ t2 _ h; exact revFin.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨revFin.symm k, ?_, revFin.apply_symm_apply k⟩
      simp [hk]
  have hsum :
      (Finset.univ.filter (fun k : Fin r => iL k = true)).card +
        (Finset.univ.filter (fun k : Fin r => iL k = false)).card = r := by
    have hunion :
        Finset.univ.filter (fun k : Fin r => iL k = true) ∪
          Finset.univ.filter (fun k : Fin r => iL k = false) = Finset.univ := by
      ext k; cases h : iL k <;> simp [h]
    have hdisj :
        Disjoint (Finset.univ.filter (fun k : Fin r => iL k = true))
          (Finset.univ.filter (fun k : Fin r => iL k = false)) := by
      rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h1] at h2; cases h2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change (Finset.univ.filter (fun t : Fin r => (!iL (revFin t)) = true)).card = _
  rw [hcard]
  omega

private theorem splitLeft_joinFour_eq {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) (k : Fin l) :
    splitLeft ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) k =
      if h : k.val < l - r then oL ⟨k.val, h⟩ else iL ⟨k.val - (l - r), by omega⟩ := by
  dsimp only [splitLeft, splitFour, Equiv.coe_fn_symm_mk]
  by_cases h : k.val < l - r
  · rw [dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_left k.isLt, dite_eq_right h]

private theorem splitRight_joinFour_eq {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) (k : Fin l) :
    splitRight ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) k =
      if h : k.val < r then iR ⟨k.val, h⟩ else oR ⟨k.val - r, by omega⟩ := by
  dsimp only [splitRight, splitFour, Equiv.coe_fn_symm_mk]
  have h1 : ¬ (l + k.val < l - r) := by omega
  have h2 : ¬ (l + k.val < l) := by omega
  rw [dite_eq_right h1, dite_eq_right h2]
  by_cases h : k.val < r
  · have h3 : l + k.val < l + r := by omega
    rw [dite_eq_left h3, dite_eq_left h]
    congr 1; ext; dsimp; omega
  · have h3 : ¬ (l + k.val < l + r) := by omega
    rw [dite_eq_right h3, dite_eq_right h]
    congr 1; ext; dsimp; omega

private theorem filter_splitLeft_joinFour {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) :
    let emb1 : Fin (l - r) ↪ Fin l :=
      ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let emb2 : Fin r ↪ Fin l :=
      ⟨fun k => ⟨l - r + k.val, by omega⟩,
       fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    Finset.univ.filter (fun k : Fin l =>
        splitLeft ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) k = true) =
      (Finset.univ.filter (fun k : Fin (l - r) => oL k = true)).map emb1 ∪
      (Finset.univ.filter (fun k : Fin r => iL k = true)).map emb2 ∧
    Disjoint ((Finset.univ.filter (fun k : Fin (l - r) => oL k = true)).map emb1)
      ((Finset.univ.filter (fun k : Fin r => iL k = true)).map emb2) := by
  intro emb1 emb2
  refine ⟨?_, ?_⟩
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      splitLeft_joinFour_eq]
    constructor
    · intro hk
      by_cases hlt : k.val < l - r
      · left
        rw [dite_eq_left hlt] at hk
        exact ⟨⟨k.val, hlt⟩, hk, by ext; rfl⟩
      · right
        rw [dite_eq_right hlt] at hk
        refine ⟨⟨k.val - (l - r), by omega⟩, hk, ?_⟩
        apply Fin.ext
        change (l - r) + (k.val - (l - r)) = k.val
        omega
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · change (if h : j.val < l - r then oL ⟨j.val, h⟩ else iL ⟨j.val - (l - r), _⟩) = true
        rw [dite_eq_left j.isLt]; exact hj
      · change (if h : l - r + j.val < l - r then oL ⟨l - r + j.val, h⟩ else iL ⟨l - r + j.val - (l - r), _⟩) = true
        have hnot : ¬ (l - r + j.val < l - r) := by omega
        rw [dite_eq_right hnot]
        convert hj using 2; ext; dsimp; omega
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_map] at hk1 hk2
    rcases hk1 with ⟨a, _, rfl⟩
    rcases hk2 with ⟨b, _, h⟩
    have hv : (emb1 a).val = (emb2 b).val := congrArg Fin.val h.symm
    change a.val = l - r + b.val at hv
    omega

private theorem filter_splitRight_joinFour {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) :
    let emb1 : Fin r ↪ Fin l :=
      ⟨fun k => ⟨k.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let emb2 : Fin (l - r) ↪ Fin l :=
      ⟨fun k => ⟨r + k.val, by omega⟩,
       fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    Finset.univ.filter (fun k : Fin l =>
        splitRight ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) k = true) =
      (Finset.univ.filter (fun k : Fin r => iR k = true)).map emb1 ∪
      (Finset.univ.filter (fun k : Fin (l - r) => oR k = true)).map emb2 ∧
    Disjoint ((Finset.univ.filter (fun k : Fin r => iR k = true)).map emb1)
      ((Finset.univ.filter (fun k : Fin (l - r) => oR k = true)).map emb2) := by
  intro emb1 emb2
  refine ⟨?_, ?_⟩
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      splitRight_joinFour_eq]
    constructor
    · intro hk
      by_cases hlt : k.val < r
      · left
        rw [dite_eq_left hlt] at hk
        exact ⟨⟨k.val, hlt⟩, hk, by ext; rfl⟩
      · right
        rw [dite_eq_right hlt] at hk
        refine ⟨⟨k.val - r, by omega⟩, hk, ?_⟩
        apply Fin.ext
        change r + (k.val - r) = k.val
        omega
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
      · change (if h : j.val < r then iR ⟨j.val, h⟩ else oR ⟨j.val - r, _⟩) = true
        rw [dite_eq_left j.isLt]; exact hj
      · change (if h : r + j.val < r then iR ⟨r + j.val, h⟩ else oR ⟨r + j.val - r, _⟩) = true
        have hnot : ¬ (r + j.val < r) := by omega
        rw [dite_eq_right hnot]
        convert hj using 2; ext; dsimp; omega
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_map] at hk1 hk2
    rcases hk1 with ⟨a, _, rfl⟩
    rcases hk2 with ⟨b, _, h⟩
    have hv : (emb1 a).val = (emb2 b).val := congrArg Fin.val h.symm
    change a.val = r + b.val at hv
    omega

private theorem hammingWeight_splitLeft_joinFour {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) :
    hammingWeight (splitLeft ((splitFour l r hrl).symm ((oL, oR), (iL, iR)))) =
      hammingWeight oL + hammingWeight iL := by
  have ⟨hsplit, hdisj⟩ := filter_splitLeft_joinFour hrl oL oR iL iR
  unfold hammingWeight
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem hammingWeight_splitRight_joinFour {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) :
    hammingWeight (splitRight ((splitFour l r hrl).symm ((oL, oR), (iL, iR)))) =
      hammingWeight iR + hammingWeight oR := by
  have ⟨hsplit, hdisj⟩ := filter_splitRight_joinFour hrl oL oR iL iR
  unfold hammingWeight
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem posSum_splitLeft_joinFour {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) :
    posSum (splitLeft ((splitFour l r hrl).symm ((oL, oR), (iL, iR)))) =
      posSum oL + posSum iL + (l - r) * hammingWeight iL := by
  have ⟨hsplit, hdisj⟩ := filter_splitLeft_joinFour hrl oL oR iL iR
  unfold posSum hammingWeight
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have h1 : ∀ x : Fin (l - r), (⟨x.val, by omega⟩ : Fin l).val + 1 = x.val + 1 := fun _ => rfl
  have h2 : ∑ x ∈ Finset.univ.filter (fun k : Fin r => iL k = true),
      ((⟨l - r + x.val, by omega⟩ : Fin l).val + 1) =
      (l - r) * (Finset.univ.filter (fun k : Fin r => iL k = true)).card +
        ∑ x ∈ Finset.univ.filter (fun k : Fin r => iL k = true), (x.val + 1) := by
    trans ∑ x ∈ Finset.univ.filter (fun k : Fin r => iL k = true), ((l - r) + (x.val + 1))
    · apply Finset.sum_congr rfl; intro x _; dsimp; omega
    · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  change (∑ x ∈ Finset.univ.filter (fun k : Fin (l - r) => oL k = true),
      ((⟨x.val, by omega⟩ : Fin l).val + 1)) +
    (∑ x ∈ Finset.univ.filter (fun k : Fin r => iL k = true),
      ((⟨l - r + x.val, by omega⟩ : Fin l).val + 1)) = _
  rw [h2]
  change (∑ x ∈ Finset.univ.filter (fun k : Fin (l - r) => oL k = true), (x.val + 1)) + _ = _
  ring

private theorem posSum_splitRight_joinFour {l r : ℕ} (hrl : r ≤ l)
    (oL oR : SpinBasis (l - r)) (iL iR : SpinBasis r) :
    posSum (splitRight ((splitFour l r hrl).symm ((oL, oR), (iL, iR)))) =
      posSum iR + posSum oR + r * hammingWeight oR := by
  have ⟨hsplit, hdisj⟩ := filter_splitRight_joinFour hrl oL oR iL iR
  unfold posSum hammingWeight
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  have h2 : ∑ x ∈ Finset.univ.filter (fun k : Fin (l - r) => oR k = true),
      ((⟨r + x.val, by omega⟩ : Fin l).val + 1) =
      r * (Finset.univ.filter (fun k : Fin (l - r) => oR k = true)).card +
        ∑ x ∈ Finset.univ.filter (fun k : Fin (l - r) => oR k = true), (x.val + 1) := by
    trans ∑ x ∈ Finset.univ.filter (fun k : Fin (l - r) => oR k = true), (r + (x.val + 1))
    · apply Finset.sum_congr rfl; intro x _; dsimp; omega
    · rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  change (∑ x ∈ Finset.univ.filter (fun k : Fin r => iR k = true),
      ((⟨x.val, by omega⟩ : Fin l).val + 1)) +
    (∑ x ∈ Finset.univ.filter (fun k : Fin (l - r) => oR k = true),
      ((⟨r + x.val, by omega⟩ : Fin l).val + 1)) = _
  rw [h2]
  change (∑ x ∈ Finset.univ.filter (fun k : Fin r => iR k = true), (x.val + 1)) + _ = _
  ring

/-- Inner arch contraction `Φ(u)` (Prop. 2.3 proof): exact closed form via Cauchy's identity. -/
private theorem inner_arch_contraction (l r : ℕ) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    {q : ℝ} (hq : 0 < q) (u : ℕ) :
    ∑ iL : SpinBasis r,
        (if hammingWeight iL = u then
          (Real.sqrt q) ^ (2 * ((posSum iL + (l - r) * hammingWeight iL + posSum (archDual iL) : ℕ) : ℤ)) *
            ∏ t : Fin r, psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (archDual iL t)
        else 0) =
      (-1 : ℝ) ^ u * (Real.sqrt q) ^ (r ^ 2) * q ^ (u * (l - r + 1)) * qBinom q r u := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt hsq_pos
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hfac : ∀ iL : SpinBasis r,
      (Real.sqrt q) ^ (2 * ((posSum iL + (l - r) * hammingWeight iL + posSum (archDual iL) : ℕ) : ℤ)) *
          ∏ t : Fin r, psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (archDual iL t) =
        ∏ t : Fin r,
          if iL ⟨r - 1 - t.val, by omega⟩ = true then
            -((Real.sqrt q) ^ (2 * (l - t.val) + 1))
          else
            (Real.sqrt q) ^ (2 * t.val + 1) := by
    intro iL
    let revFin : Fin r ≃ Fin r :=
      { toFun := fun t => ⟨r - 1 - t.val, by omega⟩
        invFun := fun t => ⟨r - 1 - t.val, by omega⟩
        left_inv := fun t => by ext; dsimp; omega
        right_inv := fun t => by ext; dsimp; omega }
    have hpos_iL :
        posSum iL + (l - r) * hammingWeight iL =
          ∑ t : Fin r, if iL (revFin t) = true then l - t.val else 0 := by
      unfold posSum hammingWeight
      have h1 :
          ∑ t : Fin r, (if iL (revFin t) = true then l - t.val else 0) =
            ∑ k : Fin r, (if iL k = true then l - (r - 1 - k.val) else 0) := by
        rw [Fintype.sum_equiv revFin]
        intro t
        dsimp only [revFin, Equiv.coe_fn_mk]
        congr 1; omega
      rw [h1, ← Finset.sum_filter]
      have hconst : (l - r) * (Finset.univ.filter (fun k : Fin r => iL k = true)).card =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin r => iL k = true), (l - r) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hconst, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      omega
    have hpos_dual :
        posSum (archDual iL) =
          ∑ t : Fin r, if iL (revFin t) = true then 0 else t.val + 1 := by
      unfold posSum archDual
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      change (if (!iL (revFin t)) = true then t.val + 1 else 0) = _
      cases iL (revFin t) <;> simp
    have hzpow_sum : ∀ (S : Finset (Fin r)) (g : Fin r → ℤ),
        (Real.sqrt q) ^ (∑ t ∈ S, g t) = ∏ t ∈ S, (Real.sqrt q) ^ (g t) := by
      intro S g
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hsq_ne, ih]
    have hexp_sum :
        2 * ((posSum iL + (l - r) * hammingWeight iL + posSum (archDual iL) : ℕ) : ℤ) =
          ∑ t : Fin r,
            (if iL (revFin t) = true then (2 * ((l - t.val : ℕ) : ℤ)) else 2 * ((t.val + 1 : ℕ) : ℤ)) := by
      rw [hpos_iL, hpos_dual, ← Finset.sum_add_distrib]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    rw [hexp_sum, hzpow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro t _
    unfold archDual
    cases iL (revFin t)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, psiVec]
      rw [← zpow_neg_one, ← zpow_add₀ hsq_ne, ← zpow_natCast]
      congr 1; push_cast; ring
    · simp only [↓reduceIte, Bool.not_true, psiVec]
      rw [mul_neg, ← zpow_add_one₀ hsq_ne, ← zpow_natCast]
      congr 2
  let revSpin : SpinBasis r ≃ SpinBasis r :=
    { toFun := fun w t => w ⟨r - 1 - t.val, by omega⟩
      invFun := fun w t => w ⟨r - 1 - t.val, by omega⟩
      left_inv := fun w => by ext t; dsimp; congr 1; ext; dsimp; omega
      right_inv := fun w => by ext t; dsimp; congr 1; ext; dsimp; omega }
  have hwt_rev : ∀ w : SpinBasis r, hammingWeight (revSpin w) = hammingWeight w := by
    intro w
    unfold hammingWeight revSpin
    refine Finset.card_bij (fun t _ => (⟨r - 1 - t.val, by omega⟩ : Fin r)) ?_ ?_ ?_
    · intro t ht; simpa using ht
    · intro t1 _ t2 _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro k hk
      refine ⟨⟨r - 1 - k.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      simpa [show r - 1 - (r - 1 - k.val) = k.val by omega] using hk
  have hgen_poly :
      ∑ w : SpinBasis r,
          Polynomial.C
            (∏ t : Fin r,
              if w t = true then -((Real.sqrt q) ^ (2 * (l - t.val) + 1))
              else (Real.sqrt q) ^ (2 * t.val + 1)) *
            Polynomial.X ^ hammingWeight w =
        ∏ t : Fin r,
          (Polynomial.C ((Real.sqrt q) ^ (2 * t.val + 1)) +
            Polynomial.C (-((Real.sqrt q) ^ (2 * (l - t.val) + 1))) * Polynomial.X) := by
    trans ∏ t : Fin r,
        (Polynomial.C (-((Real.sqrt q) ^ (2 * (l - t.val) + 1))) * Polynomial.X +
          Polynomial.C ((Real.sqrt q) ^ (2 * t.val + 1)))
    · rw [Finset.prod_add]
      rw [Fintype.sum_equiv (spinFinsetEquiv r) _
        (fun S => (∏ t ∈ S, Polynomial.C (-((Real.sqrt q) ^ (2 * (l - t.val) + 1))) * Polynomial.X) *
          (∏ t ∈ Finset.univ \ S, Polynomial.C ((Real.sqrt q) ^ (2 * t.val + 1))))]
      · have hpow : (Finset.univ : Finset (Fin r)).powerset = Finset.univ := by ext S; simp
        rw [hpow]
      · intro w
        let S := spinFinsetEquiv r w
        have hcard : hammingWeight w = S.card := rfl
        rw [hcard, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod]
        have hprod_split :
            ∏ t : Fin r,
                (if w t = true then -((Real.sqrt q) ^ (2 * (l - t.val) + 1))
                 else (Real.sqrt q) ^ (2 * t.val + 1)) =
              (∏ t ∈ S, -((Real.sqrt q) ^ (2 * (l - t.val) + 1))) *
                (∏ t ∈ Finset.univ \ S, (Real.sqrt q) ^ (2 * t.val + 1)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin r))
            (fun t => w t = true)]
          congr 1
          · apply Finset.prod_congr rfl
            intro t ht
            have hwt : w t = true := (Finset.mem_filter.mp ht).2
            rw [ite_eq_left hwt]
          · apply Finset.prod_congr
            · ext t; simp [S, spinFinsetEquiv]
            · intro t ht
              have hwt : w t ≠ true := by
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S, spinFinsetEquiv,
                  Equiv.coe_fn_mk, Finset.mem_filter] at ht
                exact ht
              rw [ite_eq_right hwt]
        rw [hprod_split, map_mul]
        ring
    · apply Finset.prod_congr rfl
      intro t _
      ring
  have hprod_cauchy :
      ∏ t : Fin r,
          (Polynomial.C ((Real.sqrt q) ^ (2 * t.val + 1)) +
            Polynomial.C (-((Real.sqrt q) ^ (2 * (l - t.val) + 1))) * Polynomial.X) =
        ∑ k ∈ Finset.range (r + 1),
          Polynomial.C ((-1 : ℝ) ^ k * (Real.sqrt q) ^ (r ^ 2) *
            q ^ (k * (l - r + 1)) * qBinom q r k) * Polynomial.X ^ k := by
    have hpull :
        ∏ t : Fin r,
            (Polynomial.C ((Real.sqrt q) ^ (2 * t.val + 1)) +
              Polynomial.C (-((Real.sqrt q) ^ (2 * (l - t.val) + 1))) * Polynomial.X) =
          Polynomial.C (∏ t : Fin r, (Real.sqrt q) ^ (2 * t.val + 1)) *
            ∏ t : Fin r,
              (1 + Polynomial.C (-(q ^ ((l : ℤ) - 2 * t.val))) * Polynomial.X) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro t _
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul]
      have hsc : (Real.sqrt q) ^ (2 * t.val + 1) * -(q ^ ((l : ℤ) - 2 * t.val)) =
          -((Real.sqrt q) ^ (2 * (l - t.val) + 1)) := by
        rw [mul_neg, ← zpow_natCast (Real.sqrt q) (2 * t.val + 1),
          ← zpow_natCast (Real.sqrt q) (2 * (l - t.val) + 1),
          ← sqrt_zpow_two_mul hq, ← zpow_add₀ hsq_ne]
        congr 2
        have htl : t.val ≤ l := by omega
        zify [htl]; ring
      rw [hsc]
    have hsum_odd : ∏ t : Fin r, (Real.sqrt q) ^ (2 * t.val + 1) = (Real.sqrt q) ^ (r ^ 2) := by
      rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j => 2 * j + 1) r]
      congr 1
      have hodd_sum : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 * j + 1) = n ^ 2 := by
        intro n
        induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      exact hodd_sum r
    have hreindex :
        ∏ t : Fin r, (1 + Polynomial.C (-(q ^ ((l : ℤ) - 2 * t.val))) * Polynomial.X) =
          (∏ j ∈ Finset.range r, (1 + Polynomial.C (q ^ (2 * j)) * Polynomial.X)).comp
            (Polynomial.C (-(q ^ ((l : ℤ) - 2 * r + 2))) * Polynomial.X) := by
      simp only [Polynomial.prod_comp, Polynomial.add_comp, Polynomial.one_comp,
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
      rw [Fin.prod_univ_eq_prod_range (fun t => 1 + Polynomial.C (-(q ^ ((l : ℤ) - 2 * t))) * Polynomial.X) r,
        ← Finset.prod_range_reflect]
      apply Finset.prod_congr rfl
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      rw [← mul_assoc, ← map_mul]
      have hsc : q ^ (2 * j) * -(q ^ ((l : ℤ) - 2 * r + 2)) =
          -(q ^ ((l : ℤ) - 2 * ((r - 1 - j : ℕ) : ℤ))) := by
        rw [mul_neg, ← zpow_natCast q (2 * j), ← zpow_add₀ hq0]
        congr 2
        have hsub_cast : ((r - 1 - j : ℕ) : ℤ) = (r : ℤ) - 1 - (j : ℤ) := by omega
        rw [hsub_cast]; push_cast; ring
      rw [hsc]
    rw [hpull, hsum_odd, hreindex, lemma2_1_cauchy_poly r q hq]
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← map_pow, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    rw [neg_eq_neg_one_mul, mul_pow, ← zpow_natCast q (k * (r - 1)),
      ← zpow_natCast (q ^ ((l : ℤ) - 2 * r + 2)) k, ← zpow_mul]
    calc
      (Real.sqrt q) ^ (r ^ 2) * (q ^ ((k * (r - 1) : ℕ) : ℤ) * qBinom q r k) *
          ((-1 : ℝ) ^ k * q ^ (((l : ℤ) - 2 * r + 2) * (k : ℤ)))
          = (-1 : ℝ) ^ k * (Real.sqrt q) ^ (r ^ 2) *
              (q ^ ((k * (r - 1) : ℕ) : ℤ) * q ^ (((l : ℤ) - 2 * r + 2) * (k : ℤ))) *
              qBinom q r k := by ring
      _ = (-1 : ℝ) ^ k * (Real.sqrt q) ^ (r ^ 2) * q ^ (k * (l - r + 1)) * qBinom q r k := by
            rw [← zpow_add₀ hq0, ← zpow_natCast q (k * (l - r + 1))]
            congr 3
            zify [hr1, hrl]; ring
  have hcoeff := congrArg (fun P => P.coeff u) (hgen_poly.trans hprod_cauchy)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range] at hcoeff
  have hlhs_eq :
      ∑ iL : SpinBasis r,
          (if hammingWeight iL = u then
            (Real.sqrt q) ^ (2 * ((posSum iL + (l - r) * hammingWeight iL + posSum (archDual iL) : ℕ) : ℤ)) *
              ∏ t : Fin r, psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (archDual iL t)
          else 0) =
        ∑ w : SpinBasis r,
          if u = hammingWeight w then
            ∏ t : Fin r,
              if w t = true then -((Real.sqrt q) ^ (2 * (l - t.val) + 1))
              else (Real.sqrt q) ^ (2 * t.val + 1)
          else 0 := by
    simp_rw [hfac]
    rw [Fintype.sum_equiv revSpin]
    intro iL
    rw [hwt_rev iL]
    by_cases h : hammingWeight iL = u
    · rw [ite_eq_left h, ite_eq_left h.symm]; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [hlhs_eq, hcoeff]
  split_ifs with hur
  · rfl
  · rw [qBinom_eq_zero_of_lt q (by omega), mul_zero]

/-- Proposition 2.3 (Exact closed-form matrix elements of `e_i^{(l; r)}`, Eq. 2.15). -/
theorem prop2_3_closed_form (l r : ℕ) (hl : 1 ≤ l) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (q : ℝ) (hq : 0 < q) (rL sL rR sR : Fin (l + 1)) :
    fusedE l r q (rL, sL) (rR, sR) =
      if rL.val + sL.val = rR.val + sR.val then
        ((-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) / (qBinom q l rR.val * qBinom q l sR.val)) *
          ∑ a ∈ Finset.range (l - r + 1),
            q ^ (((rL.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - rL.val)) *
            qBinom q (l - r) a * qBinomInt q r ((rL.val : ℤ) - a) *
            qBinomInt q r ((rR.val : ℤ) - a) *
            qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a)
      else 0 := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hsq_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq)
  unfold fusedE fusedMatEl
  rw [prop2_2_diamond_nested l r hl hr1 hrl q hq]
  simp only [Matrix.of_apply]
  have hsum4 :
      ∑ w' : SpinBasis (2 * l), ∑ w : SpinBasis (2 * l),
          twoKet l q (rL, sL) w' * nestedArchOp l r q w' w * twoKetNorm l q (rR, sR) w =
        (qBinom q l rR.val * qBinom q l sR.val)⁻¹ *
          ∑ o : SpinBasis (l - r) × SpinBasis (l - r),
            (∑ i' : SpinBasis r × SpinBasis r,
              twoKet l q (rL, sL) ((splitFour l r hrl).symm (o, i')) *
                psiNestedWeight l r q ((splitFour l r hrl).symm (o, i'))) *
            (∑ i : SpinBasis r × SpinBasis r,
              twoKet l q (rR, sR) ((splitFour l r hrl).symm (o, i)) *
                psiNestedWeight l r q ((splitFour l r hrl).symm (o, i))) := by
    rw [Fintype.sum_equiv (splitFour l r hrl) _
      (fun p' => ∑ p : (SpinBasis (l - r) × SpinBasis (l - r)) × (SpinBasis r × SpinBasis r),
        twoKet l q (rL, sL) ((splitFour l r hrl).symm p') *
          nestedArchOp l r q ((splitFour l r hrl).symm p') ((splitFour l r hrl).symm p) *
          twoKetNorm l q (rR, sR) ((splitFour l r hrl).symm p))]
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o' _
      have houter : ∀ (o : SpinBasis (l - r) × SpinBasis (l - r)) (i' i : SpinBasis r × SpinBasis r),
          outerAgree l r ((splitFour l r hrl).symm (o', i')) ((splitFour l r hrl).symm (o, i)) ↔
            o' = o := by
        intro o i' i
        constructor
        · intro h
          apply Prod.ext
          · ext k
            have hk := h ⟨k.val, by omega⟩ (Or.inl (by dsimp; omega))
            simpa [splitFour, k.isLt] using hk
          · ext k
            have hk := h ⟨l + r + k.val, by omega⟩ (Or.inr (by dsimp; omega))
            have h1 : ¬ (l + r + k.val < l - r) := by omega
            have h2 : ¬ (l + r + k.val < l) := by omega
            have h3 : ¬ (l + r + k.val < l + r) := by omega
            simpa [splitFour, h1, h2, h3] using hk
        · rintro rfl j hj
          dsimp [splitFour]
          rcases hj with hlt | hge
          · rw [dite_eq_left hlt, dite_eq_left hlt]
          · have h1 : ¬ (j.val < l - r) := by omega
            have h2 : ¬ (j.val < l) := by omega
            have h3 : ¬ (j.val < l + r) := by omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
      have hcollapse :
          ∑ i' : SpinBasis r × SpinBasis r,
              ∑ p : (SpinBasis (l - r) × SpinBasis (l - r)) × (SpinBasis r × SpinBasis r),
                twoKet l q (rL, sL) ((splitFour l r hrl).symm (o', i')) *
                  nestedArchOp l r q ((splitFour l r hrl).symm (o', i'))
                    ((splitFour l r hrl).symm p) *
                  twoKetNorm l q (rR, sR) ((splitFour l r hrl).symm p) =
            ∑ i' : SpinBasis r × SpinBasis r, ∑ i : SpinBasis r × SpinBasis r,
              (qBinom q l rR.val * qBinom q l sR.val)⁻¹ *
                ((twoKet l q (rL, sL) ((splitFour l r hrl).symm (o', i')) *
                    psiNestedWeight l r q ((splitFour l r hrl).symm (o', i'))) *
                 (twoKet l q (rR, sR) ((splitFour l r hrl).symm (o', i)) *
                    psiNestedWeight l r q ((splitFour l r hrl).symm (o', i)))) := by
        apply Finset.sum_congr rfl
        intro i' _
        rw [Fintype.sum_prod_type]
        trans ∑ o : SpinBasis (l - r) × SpinBasis (l - r),
            if o' = o then
              ∑ i : SpinBasis r × SpinBasis r,
                (qBinom q l rR.val * qBinom q l sR.val)⁻¹ *
                  ((twoKet l q (rL, sL) ((splitFour l r hrl).symm (o', i')) *
                      psiNestedWeight l r q ((splitFour l r hrl).symm (o', i'))) *
                   (twoKet l q (rR, sR) ((splitFour l r hrl).symm (o', i)) *
                      psiNestedWeight l r q ((splitFour l r hrl).symm (o', i))))
            else 0
        · apply Finset.sum_congr rfl
          intro o _
          by_cases ho : o' = o
          · subst ho
            rw [ite_eq_left rfl]
            apply Finset.sum_congr rfl
            intro i _
            rw [nestedArchOp_apply l r hrl q, ite_eq_left ((houter o' i' i).mpr rfl)]
            unfold twoKet twoKetNorm ketNormCoeff
            rw [mul_inv]
            ring
          · rw [ite_eq_right ho]
            apply Finset.sum_eq_zero
            intro i _
            rw [nestedArchOp_apply l r hrl q, ite_eq_right (mt (houter o i' i).mp ho)]
            ring
        · rw [Finset.sum_ite_eq]
          simp
      rw [hcollapse, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i' _
      rw [Finset.mul_sum]
    · intro w'
      rw [Fintype.sum_equiv (splitFour l r hrl)]
      intro w
      simp only [Equiv.symm_apply_apply]
  rw [hsum4]
  have hinner_eval : ∀ (oL oR : SpinBasis (l - r)) (r0 s0 : Fin (l + 1)),
      ∑ i : SpinBasis r × SpinBasis r,
          twoKet l q (r0, s0) ((splitFour l r hrl).symm ((oL, oR), i)) *
            psiNestedWeight l r q ((splitFour l r hrl).symm ((oL, oR), i)) =
        if hammingWeight oL ≤ r0.val ∧ hammingWeight oL + hammingWeight oR + r = r0.val + s0.val then
          (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
              ((r0.val + s0.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
            ((-1 : ℝ) ^ (r0.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
              q ^ ((r0.val - hammingWeight oL) * (l - r + 1)) *
              qBinom q r (r0.val - hammingWeight oL))
        else 0 := by
    intro oL oR r0 s0
    rw [Fintype.sum_prod_type]
    have hpsi_val : ∀ (iL iR : SpinBasis r),
        psiNestedWeight l r q ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) =
          if iR = archDual iL then
            ∏ t : Fin r, psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (archDual iL t)
          else 0 := by
      intro iL iR
      unfold psiNestedWeight
      rw [dite_eq_left hrl]
      have hterm_eq : ∀ t : Fin r,
          psiVec q (((splitFour l r hrl).symm ((oL, oR), (iL, iR))) ⟨l - 1 - t.val, by omega⟩)
            (((splitFour l r hrl).symm ((oL, oR), (iL, iR))) ⟨l + t.val, by omega⟩) =
          psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (iR t) := by
        intro t
        dsimp [splitFour]
        have ha1 : ¬ (l - 1 - t.val < l - r) := by omega
        have ha2 : l - 1 - t.val < l := by omega
        have hb1 : ¬ (l + t.val < l - r) := by omega
        have hb2 : ¬ (l + t.val < l) := by omega
        have hb3 : l + t.val < l + r := by omega
        rw [dite_eq_right ha1, dite_eq_left ha2, dite_eq_right hb1, dite_eq_right hb2, dite_eq_left hb3]
        congr 1
        · congr 1; ext; dsimp; omega
        · congr 1; ext; dsimp; omega
      trans ∏ t : Fin r, psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (iR t)
      · apply Finset.prod_congr rfl; intro t _; exact hterm_eq t
      · by_cases hdu : iR = archDual iL
        · subst hdu; rw [ite_eq_left rfl]
        · rw [ite_eq_right hdu]
          have hex : ∃ t : Fin r, iR t ≠ archDual iL t := by
            by_contra hall; push Not at hall; exact hdu (funext hall)
          obtain ⟨t0, ht0⟩ := hex
          apply Finset.prod_eq_zero (Finset.mem_univ t0)
          unfold archDual at ht0
          cases h1 : iL ⟨r - 1 - t0.val, by omega⟩ <;> cases h2 : iR t0 <;>
            simp [psiVec, h1, h2] at ht0 ⊢
    have hcollapse_iR :
        ∑ iL : SpinBasis r, ∑ iR : SpinBasis r,
            twoKet l q (r0, s0) ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) *
              psiNestedWeight l r q ((splitFour l r hrl).symm ((oL, oR), (iL, iR))) =
          ∑ iL : SpinBasis r,
            twoKet l q (r0, s0) ((splitFour l r hrl).symm ((oL, oR), (iL, archDual iL))) *
              ∏ t : Fin r, psiVec q (iL ⟨r - 1 - t.val, by omega⟩) (archDual iL t) := by
      apply Finset.sum_congr rfl
      intro iL _
      simp only [hpsi_val iL, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcollapse_iR]
    by_cases hcond : hammingWeight oL ≤ r0.val ∧ hammingWeight oL + hammingWeight oR + r = r0.val + s0.val
    · rw [ite_eq_left hcond, ← inner_arch_contraction l r hr1 hrl hq (r0.val - hammingWeight oL),
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro iL _
      unfold twoKet ketCoeff
      rw [hammingWeight_splitLeft_joinFour hrl oL oR iL (archDual iL),
        hammingWeight_splitRight_joinFour hrl oL oR iL (archDual iL),
        hammingWeight_archDual iL]
      have hiL_le : hammingWeight iL ≤ r := by
        unfold hammingWeight
        calc (Finset.univ.filter (fun k : Fin r => iL k = true)).card
            ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
          _ = r := Fintype.card_fin r
      by_cases hu : hammingWeight iL = r0.val - hammingWeight oL
      · have h1 : hammingWeight oL + hammingWeight iL = r0.val := by omega
        have h2 : r - hammingWeight iL + hammingWeight oR = s0.val := by omega
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hu, posSum_splitLeft_joinFour hrl,
          posSum_splitRight_joinFour hrl]
        rw [← zpow_add₀ hsq_ne, ← mul_assoc, ← zpow_add₀ hsq_ne]
        congr 2
        push_cast; ring
      · have h1 : ¬ (hammingWeight oL + hammingWeight iL = r0.val) := by omega
        rw [ite_eq_right h1, ite_eq_right hu]; ring
    · rw [ite_eq_right hcond]
      apply Finset.sum_eq_zero
      intro iL _
      unfold twoKet ketCoeff
      rw [hammingWeight_splitLeft_joinFour hrl oL oR iL (archDual iL),
        hammingWeight_splitRight_joinFour hrl oL oR iL (archDual iL),
        hammingWeight_archDual iL]
      have hiL_le : hammingWeight iL ≤ r := by
        unfold hammingWeight
        calc (Finset.univ.filter (fun k : Fin r => iL k = true)).card
            ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
          _ = r := Fintype.card_fin r
      split_ifs with h1 h2
      · exfalso
        dsimp only at h1 h2
        apply hcond
        exact ⟨by omega, by omega⟩
      · simp
      · simp
      · simp
  by_cases hcons : rL.val + sL.val = rR.val + sR.val
  · rw [ite_eq_left hcons, Fintype.sum_prod_type]
    simp_rw [hinner_eval]
    have hgroup :
        ∑ oL : SpinBasis (l - r), ∑ oR : SpinBasis (l - r),
            (if hammingWeight oL ≤ rL.val ∧ hammingWeight oL + hammingWeight oR + r = rL.val + sL.val then
              (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
                  ((rL.val + sL.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                ((-1 : ℝ) ^ (rL.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
                  q ^ ((rL.val - hammingWeight oL) * (l - r + 1)) *
                  qBinom q r (rL.val - hammingWeight oL))
            else 0) *
            (if hammingWeight oL ≤ rR.val ∧ hammingWeight oL + hammingWeight oR + r = rR.val + sR.val then
              (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
                  ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                ((-1 : ℝ) ^ (rR.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
                  q ^ ((rR.val - hammingWeight oL) * (l - r + 1)) *
                  qBinom q r (rR.val - hammingWeight oL))
            else 0) =
          (-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) *
            ∑ a ∈ Finset.range (l - r + 1),
              q ^ (((rL.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - rL.val)) *
              qBinom q (l - r) a * qBinomInt q r ((rL.val : ℤ) - a) *
              qBinomInt q r ((rR.val : ℤ) - a) *
              qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) := by
      have hpart : ∀ f : SpinBasis (l - r) → ℝ,
          ∑ oL : SpinBasis (l - r), f oL =
            ∑ a ∈ Finset.range (l - r + 1),
              ∑ oL ∈ Finset.univ.filter (fun oL : SpinBasis (l - r) => hammingWeight oL = a), f oL := by
        intro f
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun oL : SpinBasis (l - r) => hammingWeight oL)
          (t := Finset.range (l - r + 1))]
        intro oL _
        rw [Finset.mem_range, Nat.lt_succ_iff]
        unfold hammingWeight
        calc (Finset.univ.filter (fun k : Fin (l - r) => oL k = true)).card
            ≤ (Finset.univ : Finset (Fin (l - r))).card := Finset.card_filter_le _ _
          _ = l - r := Fintype.card_fin (l - r)
      rw [hpart, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have halr : a ≤ l - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hok : a ≤ rL.val ∧ a ≤ rR.val ∧ a + r ≤ rR.val + sR.val ∧
          rR.val + sR.val - r - a ≤ l - r
      · rcases hok with ⟨haL, haR, hab_lo, hab_hi⟩
        set b : ℕ := rR.val + sR.val - r - a
        have hb_eq : ((rR.val : ℤ) + sR.val - r - a) = (b : ℤ) := by omega
        have huL_eq : ((rL.val : ℤ) - a) = ((rL.val - a : ℕ) : ℤ) := by omega
        have huR_eq : ((rR.val : ℤ) - a) = ((rR.val - a : ℕ) : ℤ) := by omega
        rw [hb_eq, huL_eq, huR_eq, qBinomInt_ofNat, qBinomInt_ofNat, qBinomInt_ofNat]
        have hWO : ∀ (m : ℕ),
            ∑ o ∈ Finset.univ.filter (fun o : SpinBasis (l - r) => hammingWeight o = m),
                q ^ (2 * posSum o) =
              q ^ (m * (l - r + 1)) * qBinom q (l - r) m := by
          intro m
          rw [← lemma2_1_subset_qbinom (l - r) m q hq]
          refine Finset.sum_bij (fun o _ => spinFinsetEquiv (l - r) o) ?_ ?_ ?_ ?_
          · intro o ho
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp ho).2⟩
          · intro o1 _ o2 _ h; exact (spinFinsetEquiv (l - r)).injective h
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            refine ⟨(spinFinsetEquiv (l - r)).symm S, ?_, (spinFinsetEquiv (l - r)).apply_symm_apply S⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            change ((spinFinsetEquiv (l - r)) ((spinFinsetEquiv (l - r)).symm S)).card = m
            rw [(spinFinsetEquiv (l - r)).apply_symm_apply S]
            exact hS.2
          · intro o _; rfl
        have hsign :
            (-1 : ℝ) ^ (rL.val - a) * (-1 : ℝ) ^ (rR.val - a) =
              (-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) := by
          rw [← pow_add, ← zpow_natCast]
          have hpar : Even (((rL.val - a + (rR.val - a) : ℕ) : ℤ) - ((sL.val : ℤ) - (sR.val : ℤ))) := by
            refine ⟨(rL.val : ℤ) - a, ?_⟩
            omega
          obtain ⟨k, hk⟩ := hpar
          have heq : (((rL.val - a + (rR.val - a) : ℕ) : ℤ)) =
              ((sL.val : ℤ) - (sR.val : ℤ)) + 2 * k := by omega
          rw [heq, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
          simp
        have hinner_a :
            ∑ oL ∈ Finset.univ.filter (fun oL : SpinBasis (l - r) => hammingWeight oL = a),
                ∑ oR : SpinBasis (l - r),
                  (if hammingWeight oL ≤ rL.val ∧ hammingWeight oL + hammingWeight oR + r = rL.val + sL.val then
                    (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
                        ((rL.val + sL.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                      ((-1 : ℝ) ^ (rL.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
                        q ^ ((rL.val - hammingWeight oL) * (l - r + 1)) *
                        qBinom q r (rL.val - hammingWeight oL))
                  else 0) *
                  (if hammingWeight oL ≤ rR.val ∧ hammingWeight oL + hammingWeight oR + r = rR.val + sR.val then
                    (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
                        ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                      ((-1 : ℝ) ^ (rR.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
                        q ^ ((rR.val - hammingWeight oL) * (l - r + 1)) *
                        qBinom q r (rR.val - hammingWeight oL))
                  else 0) =
              ((∑ oL ∈ Finset.univ.filter (fun oL : SpinBasis (l - r) => hammingWeight oL = a),
                  q ^ (2 * posSum oL)) *
               (∑ oR ∈ Finset.univ.filter (fun oR : SpinBasis (l - r) => hammingWeight oR = b),
                  q ^ (2 * posSum oR))) *
              ((-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) *
                q ^ ((2 * r * b + r ^ 2 + (rL.val - a) * (l - r + 1) + (rR.val - a) * (l - r + 1) : ℕ) -
                    ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                qBinom q r (rL.val - a) * qBinom q r (rR.val - a)) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro oL hoL
          have hwa : hammingWeight oL = a := (Finset.mem_filter.mp hoL).2
          rw [Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro oR _
          by_cases hwb : hammingWeight oR = b
          · have hc1 : hammingWeight oL ≤ rL.val ∧
                hammingWeight oL + hammingWeight oR + r = rL.val + sL.val := by omega
            have hc2 : hammingWeight oL ≤ rR.val ∧
                hammingWeight oL + hammingWeight oR + r = rR.val + sR.val := by omega
            rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left hwb, hwa, hwb, hcons]
            have hsq_comb :
                (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                    ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                    ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                ((Real.sqrt q) ^ (r ^ 2) * (Real.sqrt q) ^ (r ^ 2)) =
                  q ^ (2 * posSum oL) * q ^ (2 * posSum oR) *
                    q ^ (((2 * r * b + r ^ 2 : ℕ) : ℤ) -
                      ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) := by
              rw [← zpow_natCast (Real.sqrt q) (r ^ 2), ← zpow_add₀ hsq_ne, ← zpow_add₀ hsq_ne,
                ← zpow_add₀ hsq_ne]
              have hexp :
                  (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                      ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) +
                  (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                      ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) +
                  (((r ^ 2 : ℕ) : ℤ) + ((r ^ 2 : ℕ) : ℤ)) =
                    2 * (((2 * posSum oL : ℕ) : ℤ) + ((2 * posSum oR : ℕ) : ℤ) +
                      (((2 * r * b + r ^ 2 : ℕ) : ℤ) -
                        ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1))) := by
                push_cast; ring
              rw [hexp, sqrt_zpow_two_mul hq, zpow_add₀ hq0, zpow_add₀ hq0,
                zpow_natCast, zpow_natCast]
            have hq_comb :
                q ^ (((2 * r * b + r ^ 2 : ℕ) : ℤ) -
                      ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                q ^ ((rL.val - a) * (l - r + 1)) * q ^ ((rR.val - a) * (l - r + 1)) =
                  q ^ ((2 * r * b + r ^ 2 + (rL.val - a) * (l - r + 1) +
                        (rR.val - a) * (l - r + 1) : ℕ) -
                      ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) := by
              rw [← zpow_natCast q ((rL.val - a) * (l - r + 1)),
                ← zpow_natCast q ((rR.val - a) * (l - r + 1)),
                ← zpow_add₀ hq0, ← zpow_add₀ hq0]
              congr 1; push_cast; ring
            calc
              (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                  ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                ((-1 : ℝ) ^ (rL.val - a) * (Real.sqrt q) ^ (r ^ 2) *
                  q ^ ((rL.val - a) * (l - r + 1)) * qBinom q r (rL.val - a)) *
                ((Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                    ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                  ((-1 : ℝ) ^ (rR.val - a) * (Real.sqrt q) ^ (r ^ 2) *
                    q ^ ((rR.val - a) * (l - r + 1)) * qBinom q r (rR.val - a)))
                  = ((Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                        ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                      (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * b : ℕ) : ℤ) -
                        ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                      ((Real.sqrt q) ^ (r ^ 2) * (Real.sqrt q) ^ (r ^ 2))) *
                    ((-1 : ℝ) ^ (rL.val - a) * (-1 : ℝ) ^ (rR.val - a)) *
                    q ^ ((rL.val - a) * (l - r + 1)) * q ^ ((rR.val - a) * (l - r + 1)) *
                    qBinom q r (rL.val - a) * qBinom q r (rR.val - a) := by ring
              _ = q ^ (2 * posSum oL) * q ^ (2 * posSum oR) *
                    ((-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) *
                      (q ^ (((2 * r * b + r ^ 2 : ℕ) : ℤ) -
                          ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                        q ^ ((rL.val - a) * (l - r + 1)) * q ^ ((rR.val - a) * (l - r + 1))) *
                      qBinom q r (rL.val - a) * qBinom q r (rR.val - a)) := by
                    rw [hsq_comb, hsign]; ring
              _ = _ := by rw [hq_comb]
          · have hnc2 : ¬ (hammingWeight oL ≤ rR.val ∧
                hammingWeight oL + hammingWeight oR + r = rR.val + sR.val) := by omega
            rw [ite_eq_right hnc2, ite_eq_right hwb, mul_zero]
        rw [hinner_a, hWO a, hWO b]
        have hq_final :
            q ^ (a * (l - r + 1)) * q ^ (b * (l - r + 1)) *
                q ^ ((2 * r * b + r ^ 2 + (rL.val - a) * (l - r + 1) +
                      (rR.val - a) * (l - r + 1) : ℕ) -
                    ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) =
              q ^ (((rL.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - rL.val)) := by
          rw [← zpow_natCast q (a * (l - r + 1)), ← zpow_natCast q (b * (l - r + 1)),
            ← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1
          have hb_int : (b : ℤ) = (rR.val : ℤ) + (sR.val : ℤ) - (r : ℤ) - (a : ℤ) := by omega
          zify [hrl, haL, haR]
          rw [hb_int]
          ring
        calc
          q ^ (a * (l - r + 1)) * qBinom q (l - r) a * (q ^ (b * (l - r + 1)) * qBinom q (l - r) b) *
              ((-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) *
                q ^ ((2 * r * b + r ^ 2 + (rL.val - a) * (l - r + 1) +
                      (rR.val - a) * (l - r + 1) : ℕ) -
                    ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                qBinom q r (rL.val - a) * qBinom q r (rR.val - a))
              = (-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) *
                  ((q ^ (a * (l - r + 1)) * q ^ (b * (l - r + 1)) *
                    q ^ ((2 * r * b + r ^ 2 + (rL.val - a) * (l - r + 1) +
                          (rR.val - a) * (l - r + 1) : ℕ) -
                        ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1))) *
                  qBinom q (l - r) a * qBinom q r (rL.val - a) * qBinom q r (rR.val - a) *
                  qBinom q (l - r) b) := by ring
          _ = _ := by rw [hq_final]
      · have hlhs0 :
            ∑ oL ∈ Finset.univ.filter (fun oL : SpinBasis (l - r) => hammingWeight oL = a),
                ∑ oR : SpinBasis (l - r),
                  (if hammingWeight oL ≤ rL.val ∧ hammingWeight oL + hammingWeight oR + r = rL.val + sL.val then
                    (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
                        ((rL.val + sL.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                      ((-1 : ℝ) ^ (rL.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
                        q ^ ((rL.val - hammingWeight oL) * (l - r + 1)) *
                        qBinom q r (rL.val - hammingWeight oL))
                  else 0) *
                  (if hammingWeight oL ≤ rR.val ∧ hammingWeight oL + hammingWeight oR + r = rR.val + sR.val then
                    (Real.sqrt q) ^ (2 * ((posSum oL + posSum oR + r * hammingWeight oR : ℕ) : ℤ) -
                        ((rR.val + sR.val : ℕ) : ℤ) * ((l : ℤ) + 1)) *
                      ((-1 : ℝ) ^ (rR.val - hammingWeight oL) * (Real.sqrt q) ^ (r ^ 2) *
                        q ^ ((rR.val - hammingWeight oL) * (l - r + 1)) *
                        qBinom q r (rR.val - hammingWeight oL))
                  else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro oL hoL
          have hwa : hammingWeight oL = a := (Finset.mem_filter.mp hoL).2
          apply Finset.sum_eq_zero
          intro oR _
          have hwR : hammingWeight oR ≤ l - r := by
            unfold hammingWeight
            calc (Finset.univ.filter (fun k : Fin (l - r) => oR k = true)).card
                ≤ (Finset.univ : Finset (Fin (l - r))).card := Finset.card_filter_le _ _
              _ = l - r := Fintype.card_fin (l - r)
          split_ifs with h1 h2
          · exfalso; apply hok; omega
          · simp
          · simp
          · simp
        have hrhs0 :
            qBinomInt q r ((rL.val : ℤ) - a) * qBinomInt q r ((rR.val : ℤ) - a) *
              qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) = 0 := by
          by_cases h1 : a ≤ rL.val
          · by_cases h2 : a ≤ rR.val
            · by_cases h3 : a + r ≤ rR.val + sR.val
              · have h4 : (l - r : ℕ) < ((rR.val : ℤ) + sR.val - r - a) := by omega
                rw [qBinomInt_eq_zero_of_gt q (l - r) h4, mul_zero]
              · rw [qBinomInt_eq_zero_of_neg q (l - r) (by omega), mul_zero]
            · have hneg : (rR.val : ℤ) - a < 0 := by omega
              rw [qBinomInt_eq_zero_of_neg q r hneg, mul_zero, zero_mul]
          · have hneg : (rL.val : ℤ) - a < 0 := by omega
            rw [qBinomInt_eq_zero_of_neg q r hneg, zero_mul, zero_mul]
        rw [hlhs0]
        calc
          (0 : ℝ) = (-1 : ℝ) ^ ((sL.val : ℤ) - (sR.val : ℤ)) *
              (q ^ (((rL.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - rL.val)) *
              qBinom q (l - r) a *
              (qBinomInt q r ((rL.val : ℤ) - a) * qBinomInt q r ((rR.val : ℤ) - a) *
                qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a))) := by rw [hrhs0]; ring
          _ = _ := by ring
    rw [hgroup, div_eq_mul_inv]
    ring
  · rw [ite_eq_right hcons, Fintype.sum_prod_type]
    have hzero :
        ∑ oL : SpinBasis (l - r), ∑ oR : SpinBasis (l - r),
            (∑ i' : SpinBasis r × SpinBasis r,
              twoKet l q (rL, sL) ((splitFour l r hrl).symm ((oL, oR), i')) *
                psiNestedWeight l r q ((splitFour l r hrl).symm ((oL, oR), i'))) *
            (∑ i : SpinBasis r × SpinBasis r,
              twoKet l q (rR, sR) ((splitFour l r hrl).symm ((oL, oR), i)) *
                psiNestedWeight l r q ((splitFour l r hrl).symm ((oL, oR), i))) = 0 := by
      apply Finset.sum_eq_zero
      intro oL _
      apply Finset.sum_eq_zero
      intro oR _
      rw [hinner_eval oL oR rL sL, hinner_eval oL oR rR sR]
      split_ifs with h1 h2
      · exfalso; exact hcons (by omega)
      · simp
      · simp
      · simp
    rw [hzero, mul_zero]

/-- Proposition 2.3 (Zero column sums): every column of `fusedM l r q` sums to zero (`1 ≤ r ≤ l`). -/
theorem prop2_3_zero_col_sum (l r : ℕ) (hl : 1 ≤ l) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (q : ℝ) (hq : 0 < q) (col : TwoSite l) :
    ∑ row : TwoSite l, fusedM l r q row col = 0 := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  rcases col with ⟨rR, sR⟩
  have hM : ∀ row : TwoSite l,
      fusedM l r q row (rR, sR) =
        -(q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)))) * fusedE l r q row (rR, sR) := by
    intro row; simp [fusedM, simConj]
  simp_rw [hM, prop2_3_closed_form l r hl hr1 hrl q hq]
  have hpull :
      ∑ row : TwoSite l,
          -(q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)))) *
            (if row.1.val + row.2.val = rR.val + sR.val then
              ((-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) / (qBinom q l rR.val * qBinom q l sR.val)) *
                ∑ a ∈ Finset.range (l - r + 1),
                  q ^ (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - row.1.val)) *
                  qBinom q (l - r) a * qBinomInt q r ((row.1.val : ℤ) - a) *
                  qBinomInt q r ((rR.val : ℤ) - a) *
                  qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a)
            else 0) =
        -(qBinom q l rR.val * qBinom q l sR.val)⁻¹ *
          ∑ a ∈ Finset.range (l - r + 1),
            qBinom q (l - r) a * qBinomInt q r ((rR.val : ℤ) - a) *
              qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) *
              ∑ row : TwoSite l,
                if row.1.val + row.2.val = rR.val + sR.val then
                  (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
                    q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                      (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                        r * ((sR.val : ℤ) - row.1.val))) *
                    qBinomInt q r ((row.1.val : ℤ) - a)
                else 0 := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    by_cases hc : row.1.val + row.2.val = rR.val + sR.val
    · rw [ite_eq_left hc]
      simp_rw [ite_eq_left hc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hqm :
          q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ))) *
              q ^ (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - row.1.val)) =
            q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
              (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - row.1.val))) :=
        (zpow_add₀ hq0 _ _).symm
      rw [div_eq_mul_inv]
      calc
        -(q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)))) *
            (((-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) * (qBinom q l rR.val * qBinom q l sR.val)⁻¹) *
              (q ^ (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) + r * ((sR.val : ℤ) - row.1.val)) *
              qBinom q (l - r) a * qBinomInt q r ((row.1.val : ℤ) - a) *
              qBinomInt q r ((rR.val : ℤ) - a) *
              qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a)))
            = -(qBinom q l rR.val * qBinom q l sR.val)⁻¹ *
                (qBinom q (l - r) a * qBinomInt q r ((rR.val : ℤ) - a) *
                  qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) *
                  ((-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
                    (q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ))) *
                      q ^ (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                        r * ((sR.val : ℤ) - row.1.val))) *
                    qBinomInt q r ((row.1.val : ℤ) - a))) := by ring
        _ = _ := by rw [hqm]
    · rw [ite_eq_right hc, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro a _
      rw [ite_eq_right hc]; ring
  rw [hpull]
  suffices hzero : ∀ a ∈ Finset.range (l - r + 1),
      qBinom q (l - r) a * qBinomInt q r ((rR.val : ℤ) - a) *
        qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) *
        ∑ row : TwoSite l,
          (if row.1.val + row.2.val = rR.val + sR.val then
            (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
              q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                  r * ((sR.val : ℤ) - row.1.val))) *
              qBinomInt q r ((row.1.val : ℤ) - a)
          else 0) = 0 by
    rw [Finset.sum_eq_zero hzero, mul_zero]
  intro a ha
  have halr : a ≤ l - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  by_cases hvalid : a ≤ rR.val ∧ a + r ≤ rR.val + sR.val ∧ rR.val + sR.val - r - a ≤ l - r
  · rcases hvalid with ⟨haR, hlo, hhi⟩
    suffices hsum0 :
        ∑ row : TwoSite l,
            (if row.1.val + row.2.val = rR.val + sR.val then
              (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
                q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                  (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                    r * ((sR.val : ℤ) - row.1.val))) *
                qBinomInt q r ((row.1.val : ℤ) - a)
            else 0) = 0 by
      rw [hsum0, mul_zero]
    let supp : Finset (TwoSite l) :=
      Finset.univ.filter fun row : TwoSite l =>
        row.1.val + row.2.val = rR.val + sR.val ∧ a ≤ row.1.val ∧ row.1.val ≤ a + r
    have hrestrict :
        ∑ row : TwoSite l,
            (if row.1.val + row.2.val = rR.val + sR.val then
              (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
                q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                  (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                    r * ((sR.val : ℤ) - row.1.val))) *
                qBinomInt q r ((row.1.val : ℤ) - a)
            else 0) =
          ∑ row ∈ supp,
            (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
              q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                  r * ((sR.val : ℤ) - row.1.val))) *
              qBinomInt q r ((row.1.val : ℤ) - a) := by
      rw [← Finset.sum_subset (Finset.subset_univ supp)]
      · apply Finset.sum_congr rfl
        intro row hrow
        rw [ite_eq_left (Finset.mem_filter.mp hrow).2.1]
      · intro row _ hnot
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        split_ifs with hcons
        · by_cases ha_le : a ≤ row.1.val
          · have hgt : (r : ℤ) < (row.1.val : ℤ) - a := by omega
            rw [qBinomInt_eq_zero_of_gt q r hgt, mul_zero]
          · rw [qBinomInt_eq_zero_of_neg q r (by omega), mul_zero]
        · rfl
    have hbij :
        ∑ row ∈ supp,
            (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
              q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                  r * ((sR.val : ℤ) - row.1.val))) *
              qBinomInt q r ((row.1.val : ℤ) - a) =
          ((-1 : ℝ) ^ ((rR.val : ℤ) - a) *
            q ^ ((l : ℤ) * ((rR.val : ℤ) - a) + ((rR.val : ℤ) - r - a) * (l + 1) +
              r * ((sR.val : ℤ) - a))) *
          ∑ uL ∈ Finset.range (r + 1),
            (-1 : ℝ) ^ uL * q ^ ((-1 : ℤ) * ((uL : ℤ) * ((r : ℤ) - 1))) * qBinom q r uL := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun row _ => row.1.val - a) ?_ ?_ ?_ ?_
      · intro row hrow
        have h := (Finset.mem_filter.mp hrow).2
        rw [Finset.mem_range]; omega
      · intro row1 hrow1 row2 hrow2 heq
        have h1 := (Finset.mem_filter.mp hrow1).2
        have h2 := (Finset.mem_filter.mp hrow2).2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro uL huL
        have huLr : uL ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp huL)
        have h1 : a + uL < l + 1 := by omega
        have h2 : rR.val + sR.val - (a + uL) < l + 1 := by omega
        refine ⟨(⟨a + uL, h1⟩, ⟨rR.val + sR.val - (a + uL), h2⟩), ?_, by dsimp; omega⟩
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro row hrow
        have h := (Finset.mem_filter.mp hrow).2
        set uL : ℕ := row.1.val - a
        have huL_int : ((row.1.val : ℤ) - a) = (uL : ℤ) := by omega
        have hs_sub : (row.2.val : ℤ) - (sR.val : ℤ) = ((rR.val : ℤ) - a) - (uL : ℤ) := by omega
        rw [huL_int, qBinomInt_ofNat]
        have hsign :
            (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) =
              (-1 : ℝ) ^ ((rR.val : ℤ) - a) * (-1 : ℝ) ^ uL := by
          rw [hs_sub, sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg,
            zpow_natCast, ← inv_pow, inv_neg_one]
        have hpow :
            q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
                (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                  r * ((sR.val : ℤ) - row.1.val))) =
              q ^ ((l : ℤ) * ((rR.val : ℤ) - a) + ((rR.val : ℤ) - r - a) * (l + 1) +
                r * ((sR.val : ℤ) - a)) *
              q ^ ((-1 : ℤ) * ((uL : ℤ) * ((r : ℤ) - 1))) := by
          rw [← zpow_add₀ hq0]
          congr 1
          have hr1_eq : (row.1.val : ℤ) = (a : ℤ) + (uL : ℤ) := by omega
          rw [hs_sub, hr1_eq]
          ring
        rw [hsign, hpow]
        ring
    rw [hrestrict, hbij]
    have halt := lemma2_1_alt_qbinom_zero r q hq false
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right (by omega : r ≠ 0)] at halt
    rw [halt, mul_zero]
  · have hpre0 : qBinomInt q r ((rR.val : ℤ) - a) *
        qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) = 0 := by
      by_cases h1 : a ≤ rR.val
      · by_cases h2 : a + r ≤ rR.val + sR.val
        · rw [qBinomInt_eq_zero_of_gt q (l - r) (by omega), mul_zero]
        · rw [qBinomInt_eq_zero_of_neg q (l - r) (by omega), mul_zero]
      · rw [qBinomInt_eq_zero_of_neg q r (by omega), zero_mul]
    let S_row := ∑ row : TwoSite l,
        (if row.1.val + row.2.val = rR.val + sR.val then
          (-1 : ℝ) ^ ((row.2.val : ℤ) - (sR.val : ℤ)) *
            q ^ ((l : ℤ) * ((row.2.val : ℤ) - (sR.val : ℤ)) +
              (((row.1.val + rR.val : ℤ) - r - 2 * a) * (l + 1) +
                r * ((sR.val : ℤ) - row.1.val))) *
            qBinomInt q r ((row.1.val : ℤ) - a)
        else 0)
    change qBinom q (l - r) a * qBinomInt q r ((rR.val : ℤ) - a) *
        qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) * S_row = 0
    calc
      qBinom q (l - r) a * qBinomInt q r ((rR.val : ℤ) - a) *
          qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a) * S_row
          = qBinom q (l - r) a * (qBinomInt q r ((rR.val : ℤ) - a) *
              qBinomInt q (l - r) ((rR.val : ℤ) + sR.val - r - a)) * S_row := by ring
      _ = 0 := by rw [hpre0]; ring

/-! ### Corollary 2.4: Exact `q ↔ q⁻¹` Site-Swap Involution -/

/-- Spatial bit-reversal equivalence on `SpinBasis M`. -/
def bitRev (M : ℕ) : SpinBasis M ≃ SpinBasis M where
  toFun w k := w ⟨M - 1 - k.val, by omega⟩
  invFun w k := w ⟨M - 1 - k.val, by omega⟩
  left_inv w := by ext k; dsimp; congr 1; ext; dsimp; omega
  right_inv w := by ext k; dsimp; congr 1; ext; dsimp; omega

private theorem hammingWeight_bitRev {M : ℕ} (w : SpinBasis M) :
    hammingWeight (bitRev M w) = hammingWeight w := by
  unfold hammingWeight bitRev
  refine Finset.card_bij (fun k _ => (⟨M - 1 - k.val, by omega⟩ : Fin M)) ?_ ?_ ?_
  · intro k hk; simpa using hk
  · intro k1 _ k2 _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
  · intro j hj
    refine ⟨⟨M - 1 - j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [show M - 1 - (M - 1 - j.val) = j.val by omega] using hj

private theorem posSum_bitRev {M : ℕ} (w : SpinBasis M) :
    posSum (bitRev M w) + posSum w = hammingWeight w * (M + 1) := by
  unfold posSum hammingWeight bitRev
  have hbij :
      ∑ k ∈ Finset.univ.filter (fun k : Fin M => w ⟨M - 1 - k.val, by omega⟩ = true), (k.val + 1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => w j = true), (M - j.val) := by
    refine Finset.sum_bij (fun k _ => (⟨M - 1 - k.val, by omega⟩ : Fin M)) ?_ ?_ ?_ ?_
    · intro k hk; simpa using hk
    · intro k1 _ k2 _ h; ext; have := congrArg Fin.val h; dsimp at this; omega
    · intro j hj
      refine ⟨⟨M - 1 - j.val, by omega⟩, ?_, by ext; dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [show M - 1 - (M - 1 - j.val) = j.val by omega] using hj
    · intro k _; dsimp; omega
  dsimp only [bitRev, Equiv.coe_fn_mk]
  rw [hbij, ← Finset.sum_add_distrib]
  have hconst :
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => w j = true), (M - j.val + (j.val + 1)) =
        ∑ _j ∈ Finset.univ.filter (fun j : Fin M => w j = true), (M + 1) := by
    apply Finset.sum_congr rfl
    intro j _
    omega
  rw [hconst, Finset.sum_const, smul_eq_mul]

private theorem ketCoeff_bitRev_inv (l : ℕ) {q : ℝ} (hq : 0 < q) (s : ℕ) (w : SpinBasis l) :
    ketCoeff l q⁻¹ s (bitRev l w) = ketCoeff l q s w := by
  have _ := hq
  unfold ketCoeff
  rw [hammingWeight_bitRev w]
  by_cases hw : hammingWeight w = s
  · rw [ite_eq_left hw, ite_eq_left hw, Real.sqrt_inv, inv_zpow']
    congr 1
    have hps := posSum_bitRev w
    rw [hw] at hps
    have hps_int : (posSum (bitRev l w) : ℤ) + (posSum w : ℤ) = (s : ℤ) * ((l : ℤ) + 1) := by
      exact_mod_cast hps
    linarith
  · rw [ite_eq_right hw, ite_eq_right hw]

private theorem ketNormCoeff_bitRev_inv (l : ℕ) {q : ℝ} (hq : 0 < q) (s : ℕ) (w : SpinBasis l) :
    ketNormCoeff l q⁻¹ s (bitRev l w) = ketNormCoeff l q s w := by
  unfold ketNormCoeff
  rw [qBinom_inv, ketCoeff_bitRev_inv l hq s w]

private theorem splitLeft_bitRev {l : ℕ} (w : SpinBasis (2 * l)) :
    splitLeft (bitRev (2 * l) w) = bitRev l (splitRight w) := by
  ext k; unfold splitLeft splitRight bitRev; dsimp; congr 1; ext; dsimp; omega

private theorem splitRight_bitRev {l : ℕ} (w : SpinBasis (2 * l)) :
    splitRight (bitRev (2 * l) w) = bitRev l (splitLeft w) := by
  ext k; unfold splitLeft splitRight bitRev; dsimp; congr 1; ext; dsimp; omega

private theorem twoKet_bitRev_inv (l : ℕ) {q : ℝ} (hq : 0 < q) (p : TwoSite l)
    (w : SpinBasis (2 * l)) :
    twoKet l q⁻¹ (p.2, p.1) (bitRev (2 * l) w) = twoKet l q p w := by
  unfold twoKet
  rw [splitLeft_bitRev, splitRight_bitRev, ketCoeff_bitRev_inv l hq, ketCoeff_bitRev_inv l hq,
    mul_comm]

private theorem twoKetNorm_bitRev_inv (l : ℕ) {q : ℝ} (hq : 0 < q) (p : TwoSite l)
    (w : SpinBasis (2 * l)) :
    twoKetNorm l q⁻¹ (p.2, p.1) (bitRev (2 * l) w) = twoKetNorm l q p w := by
  unfold twoKetNorm
  rw [splitLeft_bitRev, splitRight_bitRev, ketNormCoeff_bitRev_inv l hq,
    ketNormCoeff_bitRev_inv l hq, mul_comm]

private theorem psiVec_inv_swap (q : ℝ) (a b : Bool) :
    psiVec q⁻¹ b a = -psiVec q a b := by
  cases a <;> cases b <;> simp [psiVec, Real.sqrt_inv]

private theorem nestedArchOp_bitRev_inv (l r : ℕ) (hrl : r ≤ l) (q : ℝ)
    (w' w : SpinBasis (2 * l)) :
    nestedArchOp l r q⁻¹ (bitRev (2 * l) w') (bitRev (2 * l) w) = nestedArchOp l r q w' w := by
  rw [nestedArchOp_apply l r hrl q⁻¹, nestedArchOp_apply l r hrl q]
  have hoa : outerAgree l r (bitRev (2 * l) w') (bitRev (2 * l) w) ↔ outerAgree l r w' w := by
    unfold outerAgree bitRev
    constructor
    · intro h j hj
      have h' := h ⟨2 * l - 1 - j.val, by omega⟩ (by dsimp; omega)
      dsimp at h'
      have heq : (⟨2 * l - 1 - (2 * l - 1 - j.val), by omega⟩ : Fin (2 * l)) = j := by
        ext; dsimp; omega
      rwa [heq] at h'
    · intro h j hj
      exact h ⟨2 * l - 1 - j.val, by omega⟩ (by dsimp; omega)
  have hpsi : ∀ u : SpinBasis (2 * l),
      psiNestedWeight l r q⁻¹ (bitRev (2 * l) u) = (-1 : ℝ) ^ r * psiNestedWeight l r q u := by
    intro u
    unfold psiNestedWeight
    rw [dite_eq_left hrl, dite_eq_left hrl]
    trans ∏ t : Fin r, (-1 : ℝ) * psiVec q (u ⟨l - 1 - t.val, by omega⟩) (u ⟨l + t.val, by omega⟩)
    · apply Finset.prod_congr rfl
      intro t _
      unfold bitRev; dsimp
      have h1 : (⟨2 * l - 1 - (l - 1 - t.val), by omega⟩ : Fin (2 * l)) = ⟨l + t.val, by omega⟩ := by
        ext; dsimp; omega
      have h2 : (⟨2 * l - 1 - (l + t.val), by omega⟩ : Fin (2 * l)) = ⟨l - 1 - t.val, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, h2, psiVec_inv_swap]
      ring
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : outerAgree l r w' w
  · rw [ite_eq_left (hoa.mpr h), ite_eq_left h, hpsi w', hpsi w]
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; simp
    calc
      ((-1 : ℝ) ^ r * psiNestedWeight l r q w') * ((-1 : ℝ) ^ r * psiNestedWeight l r q w)
          = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (psiNestedWeight l r q w' * psiNestedWeight l r q w) := by ring
      _ = psiNestedWeight l r q w' * psiNestedWeight l r q w := by rw [hsq, one_mul]
  · rw [ite_eq_right (mt hoa.mp h), ite_eq_right h]

theorem fusedE_inv_swap (l r : ℕ) (hl : 1 ≤ l) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (q : ℝ) (hq : 0 < q) (pL pR : TwoSite l) :
    fusedE l r q⁻¹ (pL.2, pL.1) (pR.2, pR.1) = fusedE l r q pL pR := by
  unfold fusedE fusedMatEl
  rw [prop2_2_diamond_nested l r hl hr1 hrl q⁻¹ (inv_pos.mpr hq),
    prop2_2_diamond_nested l r hl hr1 hrl q hq]
  simp only [Matrix.of_apply]
  rw [← Fintype.sum_equiv (bitRev (2 * l))
    (fun w' => ∑ w : SpinBasis (2 * l),
      twoKet l q⁻¹ (pL.2, pL.1) (bitRev (2 * l) w') *
        nestedArchOp l r q⁻¹ (bitRev (2 * l) w') (bitRev (2 * l) w) *
        twoKetNorm l q⁻¹ (pR.2, pR.1) (bitRev (2 * l) w))
    (fun w' => ∑ w : SpinBasis (2 * l),
      twoKet l q⁻¹ (pL.2, pL.1) w' * nestedArchOp l r q⁻¹ w' w * twoKetNorm l q⁻¹ (pR.2, pR.1) w)]
  · apply Finset.sum_congr rfl
    intro w' _
    apply Finset.sum_congr rfl
    intro w _
    rw [twoKet_bitRev_inv l hq, twoKetNorm_bitRev_inv l hq, nestedArchOp_bitRev_inv l r hrl q]
  · intro w'
    exact Fintype.sum_equiv (bitRev (2 * l))
      (fun w => twoKet l q⁻¹ (pL.2, pL.1) (bitRev (2 * l) w') *
        nestedArchOp l r q⁻¹ (bitRev (2 * l) w') (bitRev (2 * l) w) *
        twoKetNorm l q⁻¹ (pR.2, pR.1) (bitRev (2 * l) w))
      (fun w => twoKet l q⁻¹ (pL.2, pL.1) (bitRev (2 * l) w') *
        nestedArchOp l r q⁻¹ (bitRev (2 * l) w') w *
        twoKetNorm l q⁻¹ (pR.2, pR.1) w)
      (fun _ => rfl)

theorem swapMatrix_conj_apply (l : ℕ) (A : Matrix (TwoSite l) (TwoSite l) ℝ) (pL pR : TwoSite l) :
    (swapMatrix l * A * swapMatrix l) pL pR = A (pL.2, pL.1) (pR.2, pR.1) := by
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul]
  have h1 : ∀ x : TwoSite l,
      ∑ y : TwoSite l, (if pL = (y.2, y.1) then A y x else 0) = A (pL.2, pL.1) x := by
    intro x
    trans ∑ y : TwoSite l, if y = (pL.2, pL.1) then A y x else 0
    · apply Finset.sum_congr rfl
      intro y _
      have hiff : pL = (y.2, y.1) ↔ y = (pL.2, pL.1) := by
        rcases pL with ⟨a, b⟩; rcases y with ⟨c, d⟩
        simp only [Prod.mk.injEq, and_comm, eq_comm]
      by_cases h : y = (pL.2, pL.1)
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
    · simp
  simp_rw [h1]
  rw [Finset.sum_ite_eq']
  simp

theorem fusedM_inv_swap (l r : ℕ) (hl : 1 ≤ l) (hr1 : 1 ≤ r) (hrl : r ≤ l)
    (q : ℝ) (hq : 0 < q) :
    fusedM l r q⁻¹ = swapMatrix l * fusedM l r q * swapMatrix l := by
  ext pL pR
  rw [swapMatrix_conj_apply]
  simp only [fusedM, simConj, Matrix.neg_apply, Matrix.of_apply]
  have hE := fusedE_inv_swap l r hl hr1 hrl q hq (pL.2, pL.1) (pR.2, pR.1)
  have hpL : ((pL.2, pL.1).2, (pL.2, pL.1).1) = pL := by rcases pL with ⟨a, b⟩; rfl
  have hpR : ((pR.2, pR.1).2, (pR.2, pR.1).1) = pR := by rcases pR with ⟨a, b⟩; rfl
  rw [hpL, hpR] at hE
  rw [hE]
  by_cases hcons : pL.1.val + pL.2.val = pR.1.val + pR.2.val
  · have hpow :
        (q⁻¹) ^ ((l : ℤ) * ((pL.2.val : ℤ) - (pR.2.val : ℤ))) =
          q ^ ((l : ℤ) * ((pL.1.val : ℤ) - (pR.1.val : ℤ))) := by
      rw [inv_zpow']
      congr 1
      have hdiff : (pL.1.val : ℤ) - (pR.1.val : ℤ) = -((pL.2.val : ℤ) - (pR.2.val : ℤ)) := by omega
      rw [hdiff]; ring
    rw [hpow]
  · have hE0 : fusedE l r q (pL.2, pL.1) (pR.2, pR.1) = 0 := by
      rw [prop2_3_closed_form l r hl hr1 hrl q hq]
      rw [ite_eq_right (by omega)]
    rw [hE0]; ring

/-- Corollary 2.4 (Exact `q ↔ q⁻¹` site-swap involution for `combM`). -/
theorem cor2_4_q_inv_swap (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) (c : Fin l → ℝ) :
    combM l q⁻¹ c = swapMatrix l * combM l q c * swapMatrix l := by
  unfold combM
  rw [Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [qBinom_inv, fusedM_inv_swap l (r.val + 1) hl (Nat.succ_pos r.val) r.isLt q hq,
    Matrix.mul_smul, Matrix.smul_mul]

/-! ### Convenience linearity and swap-invariance lemmas for `combM`, `IsMarkovGen`, `IsStrictlyPosGen` -/

theorem combM_zero_col_sum (l : ℕ) (hl : 1 ≤ l) (q : ℝ) (hq : 0 < q) (c : Fin l → ℝ)
    (col : TwoSite l) :
    ∑ row : TwoSite l, combM l q c row col = 0 := by
  unfold combM
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro r _
  rw [← Finset.mul_sum, prop2_3_zero_col_sum l (r.val + 1) hl (Nat.succ_pos r.val) r.isLt q hq col,
    mul_zero]

theorem combM_add (l : ℕ) (q : ℝ) (c d : Fin l → ℝ) :
    combM l q (c + d) = combM l q c + combM l q d := by
  unfold combM
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Pi.add_apply, mul_add, add_smul]

theorem combM_smul (l : ℕ) (q a : ℝ) (c : Fin l → ℝ) :
    combM l q (a • c) = a • combM l q c := by
  unfold combM
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  ring

theorem combM_sum {ι : Type*} (S : Finset ι) (l : ℕ) (q : ℝ) (f : ι → Fin l → ℝ) :
    combM l q (∑ m ∈ S, f m) = ∑ m ∈ S, combM l q (f m) := by
  classical
  induction S using Finset.induction with
  | empty => simp [combM]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, combM_add, ih]

theorem simConj_one (l : ℕ) (q : ℝ) : simConj l q 1 = 1 := by
  ext pL pR
  simp only [simConj, Matrix.of_apply, Matrix.one_apply]
  by_cases h : pL = pR
  · subst h; simp
  · simp [h]

theorem simConj_add (l : ℕ) (q : ℝ) (A B : Matrix (TwoSite l) (TwoSite l) ℝ) :
    simConj l q (A + B) = simConj l q A + simConj l q B := by
  ext pL pR; simp [simConj, mul_add]

theorem simConj_smul (l : ℕ) (q a : ℝ) (A : Matrix (TwoSite l) (TwoSite l) ℝ) :
    simConj l q (a • A) = a • simConj l q A := by
  ext pL pR; simp [simConj]; ring

theorem simConj_sum {ι : Type*} (S : Finset ι) (l : ℕ) (q : ℝ)
    (f : ι → Matrix (TwoSite l) (TwoSite l) ℝ) :
    simConj l q (∑ m ∈ S, f m) = ∑ m ∈ S, simConj l q (f m) := by
  classical
  induction S using Finset.induction with
  | empty => ext pL pR; simp [simConj]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, simConj_add, ih]

theorem isMarkovGen_iff_swap {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) :
    IsMarkovGen (swapMatrix l * M * swapMatrix l) ↔ IsMarkovGen M := by
  let sw : TwoSite l ≃ TwoSite l := Equiv.prodComm (Fin (l + 1)) (Fin (l + 1))
  have hsw : ∀ pL pR, (swapMatrix l * M * swapMatrix l) pL pR = M (sw pL) (sw pR) :=
    swapMatrix_conj_apply l M
  constructor
  · rintro ⟨hcol, hoff, hdiag⟩
    refine ⟨?_, ?_, ?_⟩
    · intro col
      have h := hcol (sw col)
      simp_rw [hsw] at h
      have hsw2 : sw (sw col) = col := by rcases col with ⟨a, b⟩; rfl
      rw [hsw2] at h
      rw [Fintype.sum_equiv sw (fun row => M (sw row) col) (fun row => M row col) (fun _ => rfl)] at h
      exact h
    · intro row col hne
      have h := hoff (sw row) (sw col) (fun heq => hne (sw.injective heq))
      rw [hsw] at h
      have h1 : sw (sw row) = row := by rcases row with ⟨a, b⟩; rfl
      have h2 : sw (sw col) = col := by rcases col with ⟨a, b⟩; rfl
      rwa [h1, h2] at h
    · intro col
      have h := hdiag (sw col)
      rw [hsw] at h
      have h2 : sw (sw col) = col := by rcases col with ⟨a, b⟩; rfl
      rwa [h2] at h
  · rintro ⟨hcol, hoff, hdiag⟩
    refine ⟨?_, ?_, ?_⟩
    · intro col
      simp_rw [hsw]
      rw [Fintype.sum_equiv sw (fun row => M (sw row) (sw col)) (fun row => M row (sw col))
        (fun _ => rfl)]
      exact hcol (sw col)
    · intro row col hne
      rw [hsw]
      exact hoff (sw row) (sw col) (fun heq => hne (sw.injective heq))
    · intro col
      rw [hsw]
      exact hdiag (sw col)

theorem isStrictlyPosGen_iff_swap {l : ℕ} (M : Matrix (TwoSite l) (TwoSite l) ℝ) :
    IsStrictlyPosGen (swapMatrix l * M * swapMatrix l) ↔ IsStrictlyPosGen M := by
  let sw : TwoSite l ≃ TwoSite l := Equiv.prodComm (Fin (l + 1)) (Fin (l + 1))
  have hsw : ∀ pL pR, (swapMatrix l * M * swapMatrix l) pL pR = M (sw pL) (sw pR) :=
    swapMatrix_conj_apply l M
  have hpc : ∀ row col : TwoSite l,
      IsParticleConservingOffDiag (sw row) (sw col) ↔ IsParticleConservingOffDiag row col := by
    intro row col
    unfold IsParticleConservingOffDiag sw
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, ne_eq, Prod.swap_inj]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  constructor
  · rintro ⟨hm, hpos, hneg⟩
    refine ⟨(isMarkovGen_iff_swap M).mp hm, ?_, ?_⟩
    · intro row col h
      have h' := hpos (sw row) (sw col) ((hpc row col).mpr h)
      rw [hsw] at h'
      have h1 : sw (sw row) = row := by rcases row with ⟨a, b⟩; rfl
      have h2 : sw (sw col) = col := by rcases col with ⟨a, b⟩; rfl
      rwa [h1, h2] at h'
    · intro col h0 hl
      have h' := hneg (sw col)
        (by rcases col with ⟨a, b⟩; intro heq; apply h0; simp only [sw, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1)
        (by rcases col with ⟨a, b⟩; intro heq; apply hl; simp only [sw, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1)
      rw [hsw] at h'
      have h2 : sw (sw col) = col := by rcases col with ⟨a, b⟩; rfl
      rwa [h2] at h'
  · rintro ⟨hm, hpos, hneg⟩
    refine ⟨(isMarkovGen_iff_swap M).mpr hm, ?_, ?_⟩
    · intro row col h
      rw [hsw]
      exact hpos (sw row) (sw col) ((hpc row col).mpr h)
    · intro col h0 hl
      rw [hsw]
      exact hneg (sw col)
        (by rcases col with ⟨a, b⟩; intro heq; apply h0; simp only [sw, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1)
        (by rcases col with ⟨a, b⟩; intro heq; apply hl; simp only [sw, Equiv.prodComm_apply,
          Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1)

end MatsuiMultistateASEP
