module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

/-!
# Langlands-Dual Monomial Inequalities and Kashiwara Embedding Images

Challenge interface for Theorem 1 (Kanakubo Conjecture 4.1), Kanakubo's Criterion (21),
Kanakubo Theorem 2.5 / Nakashima-Zelevinsky Theorem 3.1, and positive integral symmetrizability
from [Zenodo DOI 10.5281/zenodo.24981059](https://doi.org/10.5281/zenodo.24981059).
-/

@[expose] public section

namespace Kanakubo

open Finset

/-- A generalized Cartan matrix `A = (a_{ij})_{i,j ∈ I}`. -/
structure GCM (I : Type*) where
  entry : I → I → ℤ
  diag : ∀ i, entry i i = 2
  off_diag_nonpos : ∀ i j, i ≠ j → entry i j ≤ 0
  zero_symm : ∀ i j, entry i j = 0 ↔ entry j i = 0

namespace GCM

variable {I : Type*}

/-- The Langlands dual generalized Cartan matrix `A^L = Aᵀ`. -/
def transpose (A : GCM I) : GCM I where
  entry i j := A.entry j i
  diag i := A.diag i
  off_diag_nonpos i j h := A.off_diag_nonpos j i h.symm
  zero_symm i j := A.zero_symm j i

/-- Existence of a positive integral symmetrizer `(d_i)_{i ∈ I}`. -/
def HasNatSymmetrizer (A : GCM I) : Prop :=
  ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i

/-- Existence of a positive symmetrizer over a linearly ordered field `K`. -/
def IsSymmetrizableOver (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : GCM I) : Prop :=
  ∃ d : I → K, (∀ i, 0 < d i) ∧ ∀ i j, d i * (A.entry i j : K) = d j * (A.entry j i : K)

end GCM

section ValidSeq

variable {I : Type*} [DecidableEq I]

/-- Kanakubo's condition (5): consecutive colors differ and every color recurs infinitely often. -/
structure IsValidSeq (ι : ℕ → I) : Prop where
  adj_ne : ∀ r : ℕ, ι r ≠ ι (r + 1)
  inf_many : ∀ (i : I) (N : ℕ), ∃ r ≥ N, ι r = i

/-- Single index of the `(t + 1)`-th occurrence of color `i` in `ι`. -/
noncomputable def posOf (ι : ℕ → I) (hι : IsValidSeq ι) : ℕ → I → ℕ
  | 0, i => Nat.find (hι.inf_many i 0)
  | t + 1, i => Nat.find (hι.inf_many i (posOf ι hι t i + 1))

end ValidSeq

section AdaptedSeq

variable {I : Type*} [DecidableEq I]

/-- Kanakubo's Definition 2.6: `ι` is adapted to `A` if it satisfies (5) and the `{i, j}`-subword
alternates whenever `a_{ij} < 0`. -/
structure IsAdapted (A : GCM I) (ι : ℕ → I) : Prop where
  valid : IsValidSeq ι
  alt : ∀ i j, A.entry i j < 0 →
    ∀ r₁ r₂, r₁ < r₂ →
      (ι r₁ = i ∨ ι r₁ = j) → (ι r₂ = i ∨ ι r₂ = j) →
      (∀ m, r₁ < m → m < r₂ → ι m ≠ i ∧ ι m ≠ j) →
      ι r₁ ≠ ι r₂

/-- Offset `p_{j, i} ∈ {0, 1}`: `0` if `i` occurs before `j` in `ι`, and `1` otherwise. -/
noncomputable def offset (ι : ℕ → I) (hι : IsValidSeq ι) (j i : I) : ℕ :=
  if posOf ι hι 0 i < posOf ι hι 0 j then 0 else 1

end AdaptedSeq

section FormsAndActions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Finitely supported integer linear forms `H` on double-indexed variables `x_{t,i}`. -/
abbrev Form (I : Type*) := (ℕ × I) →₀ ℤ

/-- Coordinate linear form `x_{t,i}`. -/
noncomputable def xCoord (u : ℕ × I) : Form I := Finsupp.single u 1

/-- Double-index root factor `β_u^A`. -/
noncomputable def betaDouble (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (u : ℕ × I) : Form I :=
  xCoord u + xCoord (u.1 + 1, u.2) +
    ∑ j : I, if A.entry u.2 j < 0 then
      A.entry u.2 j • xCoord (u.1 + offset ι hι j u.2, j)
    else 0

/-- Positive unit action at occurrence `u`. -/
noncomputable def posAction (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if 0 < φ u then φ - betaDouble A ι hι u else φ

/-- Signed unit action `S'_u`. -/
noncomputable def unitAction (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if 0 < φ u then
    φ - betaDouble A ι hι u
  else if φ u < 0 then
    Nat.casesOn u.1 φ (fun t => φ + betaDouble A ι hι (t, u.2))
  else
    φ

/-- Nakashima-Zelevinsky full piecewise-linear operator `S_u`. -/
noncomputable def nzOp (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (u : ℕ × I) (φ : Form I) : Form I :=
  if 0 < φ u then
    φ - φ u • betaDouble A ι hι u
  else
    Nat.casesOn u.1 φ (fun t => φ - φ u • betaDouble A ι hι (t, u.2))

/-- Positive unit-action orbit `U^+(b) = Ξ'^+_{s,k,ι}` of seed `x_b`. -/
inductive PosOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) : Form I → Prop
  | seed : PosOrbit A ι hι b (xCoord b)
  | step (u : ℕ × I) {φ : Form I} :
      PosOrbit A ι hι b φ → PosOrbit A ι hι b (posAction A ι hι u φ)

/-- Signed unit-action orbit `U(b) = Ξ'_{s,k,ι}` of seed `x_b`. -/
inductive SignedOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (b : ℕ × I) : Form I → Prop
  | seed : SignedOrbit A ι hι b (xCoord b)
  | step (u : ℕ × I) {φ : Form I} :
      SignedOrbit A ι hι b φ → SignedOrbit A ι hι b (unitAction A ι hι u φ)

end FormsAndActions

section MonomialCrystal

section BasicMonomial

variable {I : Type*}

/-- The abelian group `Y` of Laurent monomials `∏ Y_{s,i}^{ζ_{s,i}}`. -/
@[ext]
structure LaurentMonomial (I : Type*) where
  exp : (ℤ × I) →₀ ℤ

noncomputable instance : One (LaurentMonomial I) := ⟨⟨0⟩⟩
noncomputable instance : Mul (LaurentMonomial I) := ⟨fun X Y => ⟨X.exp + Y.exp⟩⟩
noncomputable instance : Inv (LaurentMonomial I) := ⟨fun X => ⟨-X.exp⟩⟩

/-- Generator variable `Y_{s,i}` (`s ∈ ℤ, i ∈ I`). -/
noncomputable def YVar (s : ℤ) (i : I) : LaurentMonomial I :=
  ⟨Finsupp.single (s, i) 1⟩

lemma natPair_injective : Function.Injective (fun u : ℕ × I => ((u.1 : ℤ), u.2)) := by
  intro a b h
  exact Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- Tropicalization map `Trop : Y → H = Form I` sending `Y_{t,i} ↦ x_{t,i}` and products to sums. -/
noncomputable def trop (X : LaurentMonomial I) : Form I :=
  Finsupp.comapDomain (fun u : ℕ × I => ((u.1 : ℤ), u.2)) X.exp
    (natPair_injective.injOn)

end BasicMonomial

section DualFactors

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Langlands dual monomial root factor `A^L_{s,k}` for `g^L` with `A^L = Aᵀ`. -/
noncomputable def dualRootFactor (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (s : ℤ) (k : I) : LaurentMonomial I :=
  ⟨Finsupp.single (s, k) 1 + Finsupp.single (s + 1, k) 1 +
    ∑ j : I, if A.transpose.entry j k < 0 then
      A.transpose.entry j k • Finsupp.single (s + (offset ι hι j k : ℤ), j) 1
    else 0⟩

end DualFactors

section CrystalOperators

section PrefixSums

variable {I : Type*}

/-- Strictly lower bound below every support layer of `X`. -/
def loLayer (X : LaurentMonomial I) : ℤ :=
  (insert (0 : ℤ) (X.exp.support.image Prod.fst)).min' (Finset.insert_nonempty _ _) - 1

/-- Upper bound above or equal to every support layer of `X`. -/
def hiLayer (X : LaurentMonomial I) : ℤ :=
  (insert (0 : ℤ) (X.exp.support.image Prod.fst)).max' (Finset.insert_nonempty _ _)

lemma loLayer_lt_hiLayer (X : LaurentMonomial I) : loLayer X < hiLayer X := by
  have h0 : (0 : ℤ) ∈ insert (0 : ℤ) (X.exp.support.image Prod.fst) := Finset.mem_insert_self _ _
  have h1 := Finset.min'_le _ _ h0
  have h2 := Finset.le_max' _ _ h0
  unfold loLayer hiLayer
  exact lt_of_lt_of_le (sub_lt_self _ Int.zero_lt_one) (le_trans h1 h2)

variable [DecidableEq I]

/-- Prefix sum `∑_{k ≤ r} ζ_{k, i}` of exponents of color `i` up to layer `r`. -/
def prefixSum (X : LaurentMonomial I) (i : I) (r : ℤ) : ℤ :=
  ∑ p ∈ X.exp.support.filter (fun p => p.2 = i ∧ p.1 ≤ r), X.exp p

omit [DecidableEq I] in
lemma icc_lo_hi_nonempty (X : LaurentMonomial I) :
    (Finset.Icc (loLayer X) (hiLayer X)).Nonempty :=
  ⟨loLayer X, Finset.left_mem_Icc.mpr (le_of_lt (loLayer_lt_hiLayer X))⟩

/-- `φ_i(X) = max_{r ∈ ℤ} ∑_{k ≤ r} ζ_{k, i}`. -/
def phi (X : LaurentMonomial I) (i : I) : ℤ :=
  (Finset.Icc (loLayer X) (hiLayer X)).sup' (icc_lo_hi_nonempty X) (fun r => prefixSum X i r)

/-- Finite nonempty set of maximizers in `[loLayer X, hiLayer X]`. -/
def maxSet (X : LaurentMonomial I) (i : I) : Finset ℤ :=
  (Finset.Icc (loLayer X) (hiLayer X)).filter (fun r => prefixSum X i r = phi X i)

lemma maxSet_nonempty (X : LaurentMonomial I) (i : I) : (maxSet X i).Nonempty := by
  rcases Finset.exists_mem_eq_sup' (icc_lo_hi_nonempty X) (fun r => prefixSum X i r) with
    ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, heq.symm⟩⟩

/-- `n_{f_i}(X) = min { r ∈ ℤ | ∑_{k ≤ r} ζ_{k, i} = φ_i(X) }`. -/
def nf (X : LaurentMonomial I) (i : I) : ℤ :=
  (maxSet X i).min' (maxSet_nonempty X i)

end PrefixSums

section FintypeCrystal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Canonical lowering operator `f̃_i` on `Y` for the Langlands dual `g^L`. -/
noncomputable def fTilde (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (i : I) (X : LaurentMonomial I) : Option (LaurentMonomial I) :=
  if 0 < phi X i then some ((dualRootFactor A ι hι (nf X i) i)⁻¹ * X) else none

/-- The fundamental monomial crystal component `M_{s,k,ι}` for `g^L`. -/
inductive MonomialComp (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (s : ℕ) (k : I) :
    LaurentMonomial I → Prop
  | seed : MonomialComp A ι hι s k (YVar (s : ℤ) k)
  | step (i : I) {X X' : LaurentMonomial I} :
      MonomialComp A ι hι s k X → fTilde A ι hι i X = some X' →
      MonomialComp A ι hι s k X'

end FintypeCrystal

end CrystalOperators

end MonomialCrystal

section FormEvaluation

variable {I : Type*} [DecidableEq I]

/-- Evaluation `φ(a) = ∑_u φ(u) * a(posOf u)` of a linear form `φ ∈ H` on `a ∈ ℤ^∞`. -/
noncomputable def evalForm (ι : ℕ → I) (hι : IsValidSeq ι) (φ : Form I) (a : ℕ →₀ ℤ) : ℤ :=
  φ.sum (fun u c => c * a (posOf ι hι u.1 u.2))

end FormEvaluation

section NZCrystal

variable {I : Type*}

/-- Nakashima-Zelevinsky linear function `σ_r(a) = a_r + ∑_{l > r} a_{ι r, ι l} a_l`. -/
def sigma (A : GCM I) (ι : ℕ → I) (a : ℕ →₀ ℤ) (r : ℕ) : ℤ :=
  a r + ∑ l ∈ a.support.filter (fun l => r < l), A.entry (ι r) (ι l) * a l

/-- Strict upper bound strictly above all nonzero indices of `a`. -/
def boundSeq (a : ℕ →₀ ℤ) : ℕ := a.support.sup id + 1

variable [DecidableEq I]

/-- Witness index `≥ boundSeq a` of color `i` where `σ_r(a) = 0`. -/
noncomputable def tailIdx (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℕ :=
  Nat.find (hι.inf_many i (boundSeq a))

/-- Finite nonempty set of color-`i` indices up to `tailIdx`. -/
noncomputable def candSet (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : Finset ℕ :=
  (Finset.range (tailIdx ι hι a i + 1)).filter (fun r => ι r = i)

lemma candSet_nonempty (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    (candSet ι hι a i).Nonempty :=
  ⟨tailIdx ι hι a i,
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), (Nat.find_spec (hι.inf_many i (boundSeq a))).2⟩⟩

/-- `σ^{(i)}(a) = max_{r : ι r = i} σ_r(a)`. -/
noncomputable def sigmaMax (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℤ :=
  (candSet ι hι a i).sup' (candSet_nonempty ι hι a i) (fun r => sigma A ι a r)

/-- Finite nonempty set of maximizers in `candSet`. -/
noncomputable def maxSetZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    Finset ℕ :=
  (candSet ι hι a i).filter (fun r => sigma A ι a r = sigmaMax A ι hι a i)

lemma maxSetZ_nonempty (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) :
    (maxSetZ A ι hι a i).Nonempty := by
  obtain ⟨r, hr, heq⟩ :=
    Finset.exists_mem_eq_sup' (candSet_nonempty ι hι a i) (fun r => sigma A ι a r)
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, heq.symm⟩⟩

/-- `min M^{(i)}(a)`. -/
noncomputable def minM (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (a : ℕ →₀ ℤ) (i : I) : ℕ :=
  (maxSetZ A ι hι a i).min' (maxSetZ_nonempty A ι hι a i)

/-- Crystal lowering operator `f̃_i` on `ℤ^∞_ι`. -/
noncomputable def fTildeZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (i : I)
    (a : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  a + Finsupp.single (minM A ι hι a i) 1

/-- Image `Im(Ψ_ι) ⊆ ℤ^∞_ι` of the Kashiwara embedding of `B(∞)`. -/
inductive ImKashiwara (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : (ℕ →₀ ℤ) → Prop
  | zero : ImKashiwara A ι hι 0
  | step (i : I) {a : ℕ →₀ ℤ} : ImKashiwara A ι hι a → ImKashiwara A ι hι (fTildeZ A ι hι i a)

/-- Lowering generation predicate for an abstract highest-weight crystal `(B, u₀, fB)`. -/
inductive LoweringGen {B : Type*} (fB : I → B → B) (u₀ : B) : B → Prop
  | seed : LoweringGen fB u₀ u₀
  | step (i : I) {b : B} : LoweringGen fB u₀ b → LoweringGen fB u₀ (fB i b)

end NZCrystal

section PolyhedralEquivalenceAndMainTheorem

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `Ξ'_ι = ⋃_{b} U(b)`. -/
def XiPrime (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (Form I) :=
  ⋃ b : ℕ × I, {φ | SignedOrbit A ι hι b φ}

/-- `Σ'_ι = { a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ Ξ'_ι }`. -/
def SigmaPrime (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (ℕ →₀ ℤ) :=
  {a | ∀ φ ∈ XiPrime A ι hι, 0 ≤ evalForm ι hι φ a}

/-- Original Nakashima-Zelevinsky orbit `Ξ_ι` under full operators `S_u`. -/
inductive NZOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Form I → Prop
  | seed (b : ℕ × I) : NZOrbit A ι hι (xCoord b)
  | step (u : ℕ × I) {φ : Form I} : NZOrbit A ι hι φ → NZOrbit A ι hι (nzOp A ι hι u φ)

/-- `Σ_ι = { a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ Ξ_ι }`. -/
def SigmaNZ (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (ℕ →₀ ℤ) :=
  {a | ∀ φ, NZOrbit A ι hι φ → 0 ≤ evalForm ι hι φ a}

/-- Monomial inequality cone `{ a ∈ ℤ^∞ | φ(a) ≥ 0 ∀ φ ∈ ⋃_{s, k} Trop(M_{s,k,ι}) }`. -/
def MonomialCone (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) : Set (ℕ →₀ ℤ) :=
  {a | ∀ (s : ℕ) (k : I) (X : LaurentMonomial I),
    MonomialComp A ι hι s k X → 0 ≤ evalForm ι hι (trop X) a}

end PolyhedralEquivalenceAndMainTheorem

end Kanakubo

open Kanakubo

set_option warn.sorry false

/-- **Theorem 1 (Kanakubo Conjecture 4.1):**
For every finite index type `I`, every symmetrizable generalized Cartan matrix `A` over an
arbitrary linearly ordered field `K`, and every adapted sequence `ι`, the Kashiwara embedding
image equals the Langlands-dual monomial inequality cone as well as `Σ'_ι` and `Σ_ι`, and
the positive, signed, and tropicalized monomial orbits coincide at every seed `b`. -/
theorem kanakubo_conjecture_4_1
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι) :
    ({a | ImKashiwara A ι hA.valid a} = MonomialCone A ι hA.valid) ∧
    ({a | ImKashiwara A ι hA.valid a} = SigmaPrime A ι hA.valid) ∧
    (SigmaPrime A ι hA.valid = SigmaNZ A ι hA.valid) ∧
    (∀ b : ℕ × I,
      {φ | PosOrbit A ι hA.valid b φ} = {φ | SignedOrbit A ι hA.valid b φ} ∧
      {φ | SignedOrbit A ι hA.valid b φ} =
        trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) := by sorry

/-- **Abstract Kashiwara Embedding Version of Kanakubo Conjecture 4.1:**
For any symmetrizable generalized Cartan matrix `A`, any adapted sequence `ι`, and any
strict crystal embedding `Ψ : B → ℤ^∞_ι` from a lowering-generated highest-weight crystal
`(B, u₀, fB)`, `Set.range Ψ = MonomialCone A ι hA.valid`. -/
theorem kanakubo_conjecture_4_1_embedding
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι)
    {B : Type*} (fB : I → B → B) (u₀ : B) (hgen : ∀ b : B, LoweringGen fB u₀ b)
    (Ψ : B → (ℕ →₀ ℤ)) (hΨ0 : Ψ u₀ = 0)
    (hΨf : ∀ i b, Ψ (fB i b) = fTildeZ A ι hA.valid i (Ψ b)) :
    Set.range Ψ = MonomialCone A ι hA.valid := by sorry

/-- **Kanakubo's Criterion (21) and `Ξ'`-Positivity:**
For every symmetrizable generalized Cartan matrix `A`, every adapted sequence `ι`, and every
seed `b : ℕ × I`, the signed orbit equals the positive orbit and the tropicalized fundamental
monomial component, and every form in the signed orbit has nonnegative layer-0 coefficients. -/
theorem kanakubo_criterion_21
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι)
    (b : ℕ × I) :
    ({φ | SignedOrbit A ι hA.valid b φ} = {φ | PosOrbit A ι hA.valid b φ}) ∧
    ({φ | PosOrbit A ι hA.valid b φ} =
      trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) ∧
    (∀ φ, SignedOrbit A ι hA.valid b φ → ∀ j : I, 0 ≤ φ (0, j)) := by sorry

/-- **Kanakubo Theorem 2.5 / Nakashima-Zelevinsky Theorem 3.1:**
For any adapted sequence `ι` satisfying `Ξ'`-positivity, `Im(Ψ_ι) = Σ'_ι = Σ_ι`. -/
theorem imKashiwara_eq_sigmaPrime
    {I : Type*} [Fintype I] [DecidableEq I]
    {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (hpos : ∀ φ ∈ XiPrime A ι hA.valid, ∀ j : I, 0 ≤ φ (0, j)) :
    {a | ImKashiwara A ι hA.valid a} = SigmaPrime A ι hA.valid ∧
    SigmaPrime A ι hA.valid = SigmaNZ A ι hA.valid := by sorry

/-- **Positive Integral Symmetrizer Extraction:**
Any generalized Cartan matrix on a finite index set admitting a positive symmetrizer over
an arbitrary linearly ordered field `K` admits a positive integer symmetrizer. -/
theorem gcm_hasNatSymmetrizer_of_field
    {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) :
    A.HasNatSymmetrizer := by sorry
