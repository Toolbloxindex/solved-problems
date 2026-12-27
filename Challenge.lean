module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Polarizing the Shear in Bounded-Torsion PFR

Statements of Theorems 1, 2, and 3 from *Polarizing the Shear in Bounded-Torsion PFR:
Sharp Logarithmic Exponents, Ternary Bounds, and a Weighted-Triangle U^3 Inverse Theorem*
(Version 2.0, https://doi.org/10.5281/zenodo.25401017).
-/

@[expose] public section

namespace PFRShear.Spec

open Finset BigOperators Filter

/-- The base-2 Shannon entropy atom `eta x = - x * log_2 x`. -/
noncomputable def eta (x : ℝ) : ℝ := -x * Real.logb 2 x

/-- A discrete probability distribution on a finite type `α`. -/
@[ext]
structure FinLaw (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  sum_eq_one : ∑ a, p a = 1

/-- A positive-mass subprobability distribution on a finite type `α`. -/
@[ext]
structure SubLaw (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  mass_pos : 0 < ∑ a, p a
  mass_le_one : ∑ a, p a ≤ 1

/-- Canonical finite set of elements of an additive subgroup of a finite group. -/
noncomputable def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G :=
  @Finset.filter G (fun g => g ∈ H) (Classical.decPred _) Finset.univ

lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (g : G) : g ∈ subgroupFinset H ↔ g ∈ H := by
  unfold subgroupFinset
  simp

lemma subgroupFinset_nonempty {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : (subgroupFinset H).Nonempty :=
  ⟨0, (mem_subgroupFinset H 0).mpr H.zero_mem⟩

namespace FinLaw

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Convert a probability law to a subprobability law of mass `1`. -/
def toSubLaw (X : FinLaw α) : SubLaw α where
  p := X.p
  nonneg := X.nonneg
  mass_pos := by rw [X.sum_eq_one]; norm_num
  mass_le_one := by rw [X.sum_eq_one]

/-- Pushforward of a probability law along any map `f : α → β`. -/
noncomputable def map (X : FinLaw α) (f : α → β) : FinLaw β := by
  classical
  refine
    { p := fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.p a
      nonneg := fun b => Finset.sum_nonneg (fun a _ => X.nonneg a)
      sum_eq_one := ?_ }
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  exact X.sum_eq_one

lemma map_p (X : FinLaw α) (f : α → β) [DecidableEq β] (b : β) :
    (X.map f).p b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.p a := by
  unfold map
  simp only
  congr 1
  ext a
  simp

/-- Independent product of two probability laws. -/
def prod (X : FinLaw α) (Y : FinLaw β) : FinLaw (α × β) where
  p := fun ab => X.p ab.1 * Y.p ab.2
  nonneg := fun ab => mul_nonneg (X.nonneg ab.1) (Y.nonneg ab.2)
  sum_eq_one :=
    (Fintype.sum_prod_type (fun ab : α × β => X.p ab.1 * Y.p ab.2)).trans
      ((Finset.sum_congr rfl (fun x _ =>
        (Finset.mul_sum Finset.univ Y.p (X.p x)).symm.trans
          ((congrArg (X.p x * ·) Y.sum_eq_one).trans (mul_one (X.p x))))).trans
        X.sum_eq_one)

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniform (S : Finset α) (hS : S.Nonempty) : FinLaw α := by
  classical
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  exact
    { p := fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0
      nonneg := fun x => by split_ifs <;> positivity
      sum_eq_one := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (ne_of_gt hcard) }

/-- Uniform distribution on a subgroup `H ≤ G`. -/
noncomputable def uniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : FinLaw G :=
  uniform (subgroupFinset H) (subgroupFinset_nonempty H)

/-- First marginal of a joint law. -/
noncomputable def fst (J : FinLaw (α × β)) : FinLaw α := J.map Prod.fst

/-- Second marginal of a joint law. -/
noncomputable def snd (J : FinLaw (α × β)) : FinLaw β := J.map Prod.snd

lemma snd_p (J : FinLaw (α × β)) (b : β) : J.snd.p b = ∑ a, J.p (a, b) := by
  classical
  unfold snd
  rw [map_p]
  have h : Finset.univ.filter (fun p : α × β => p.2 = b) =
      Finset.univ.image (fun a : α => (a, b)) := by
    ext ⟨a, b'⟩
    constructor
    · intro hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, Prod.ext rfl hp.2.symm⟩
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨a', _, ha'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Prod.mk.inj ha').2.symm⟩
  rw [h, Finset.sum_image (fun a₁ _ a₂ _ h' => (Prod.mk.inj h').1)]

/-- Conditional distribution of the first coordinate given the second equals `b`. -/
noncomputable def condSnd (J : FinLaw (α × β)) (b : β) : FinLaw α := by
  classical
  by_cases hb : 0 < J.snd.p b
  · exact
      { p := fun a => J.p (a, b) / J.snd.p b
        nonneg := fun a => div_nonneg (J.nonneg (a, b)) (le_of_lt hb)
        sum_eq_one := by
          rw [← Finset.sum_div, ← snd_p]
          exact div_self (ne_of_gt hb) }
  · exact J.fst

section GroupOps

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Translation of a law on `G` by `a : G`. -/
noncomputable def translate (X : FinLaw G) (a : G) : FinLaw G :=
  X.map (fun x => x + a)

/-- Negation of a law on `G`. -/
noncomputable def neg (X : FinLaw G) : FinLaw G :=
  X.map (fun x => -x)

/-- Independent sum convolution `X + Y`. -/
noncomputable def convAdd (X Y : FinLaw G) : FinLaw G :=
  (X.prod Y).map (fun p => p.1 + p.2)

/-- Independent difference convolution `X - Y`. -/
noncomputable def convSub (X Y : FinLaw G) : FinLaw G :=
  (X.prod Y).map (fun p => p.1 - p.2)

end GroupOps

end FinLaw

/-- Base-2 Shannon entropy `H(X) = - ∑_a p(a) log_2 p(a)`. -/
noncomputable def shannonH {α : Type*} [Fintype α] (X : FinLaw α) : ℝ :=
  ∑ a, eta (X.p a)

/-- Mutual information `I(X : Y)` of a joint law `J` on `α × β`. -/
noncomputable def mutInfo {α β : Type*} [Fintype α] [Fintype β] (J : FinLaw (α × β)) : ℝ :=
  shannonH J.fst + shannonH J.snd - shannonH J

/-- `L(m) = ceil(log_2 m)` for `m ≥ 2`. -/
def logCeil (m : ℕ) : ℕ := Nat.clog 2 m

/-- A group `G` is annihilated by `m` (`m`-torsion). -/
def IsTorsion (m : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  ∀ x : G, m • x = 0

/-- Entropic Ruzsa difference distance `d(X, Y) = H(X - Y) - (H(X) + H(Y)) / 2`. -/
noncomputable def ruzsaDiff {G : Type*} [AddCommGroup G] [Fintype G] (X Y : FinLaw G) : ℝ :=
  shannonH (X.convSub Y) - (shannonH X + shannonH Y) / 2

/-- Entropic Ruzsa sum distance `D(X, Y) = H(X + Y) - (H(X) + H(Y)) / 2`. -/
noncomputable def ruzsaSum {G : Type*} [AddCommGroup G] [Fintype G] (X Y : FinLaw G) : ℝ :=
  shannonH (X.convAdd Y) - (shannonH X + shannonH Y) / 2

/-- A two-sided-admissible translation-invariant penalty functional on laws on `G`. -/
structure AdmissiblePenalty (G : Type*) [AddCommGroup G] [Fintype G] where
  val : FinLaw G → ℝ
  translate_inv : ∀ (X : FinLaw G) (a : G), val (X.translate a) = val X
  admissible : ∀ {γ : Type} [Fintype γ] (J : FinLaw (G × γ)),
    |∑ c, J.snd.p c * val (J.condSnd c) - val J.fst| ≤ mutInfo J

/-- `m_0(F) = min_{H ≤ G} F(U_H)`. -/
noncomputable def penMinSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (F : AdmissiblePenalty G) : ℝ :=
  sInf (Set.range (fun H : AddSubgroup G => F.val (FinLaw.uniformSubgroup H)))

/-- Coset mass `P(x + H) = ∑_{h ∈ H} P(x + h)` of a subprobability law `P`. -/
noncomputable def cosetMass {G : Type*} [AddCommGroup G] [Fintype G]
    (P : SubLaw G) (H : AddSubgroup G) (x : G) : ℝ :=
  ∑ h ∈ subgroupFinset H, P.p (x + h)

/-- Maximum coset mass `M_P(H) = max_{x ∈ G} P(x + H)`. -/
noncomputable def maxCosetMass {G : Type*} [AddCommGroup G] [Fintype G]
    (P : SubLaw G) (H : AddSubgroup G) : ℝ :=
  Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ (fun x => cosetMass P H x)

/-- Subgroup KL objective `log_2 |H| - H(P) - 2 log_2 M_P(H)`. -/
noncomputable def klObjective {G : Type*} [AddCommGroup G] [Fintype G]
    (P : FinLaw G) (H : AddSubgroup G) : ℝ :=
  Real.logb 2 (Nat.card H : ℝ) - shannonH P - 2 * Real.logb 2 (maxCosetMass P.toSubLaw H)

/-- Subgroup KL functional `K(P) = min_{H ≤ G} [log_2 |H| - H(P) - 2 log_2 M_P(H)]`. -/
noncomputable def subgroupKL {G : Type*} [AddCommGroup G] [Fintype G] (P : FinLaw G) : ℝ :=
  sInf (Set.range (klObjective P))

/-- Universal difference-sign diagonal penalty cap `B(m) ≤ b`. -/
def IsDiffCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (F : AdmissiblePenalty G) (X : FinLaw G),
      penMinSubgroup F - F.val X ≤ b * ruzsaDiff X X

/-- Universal sum-sign diagonal penalty cap `B_+(m) ≤ b`. -/
def IsSumCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (F : AdmissiblePenalty G) (X : FinLaw G),
      penMinSubgroup F - F.val X ≤ b * ruzsaSum X X

/-- Universal KL difference-sign cap. -/
def IsKLDiffCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (P : FinLaw G), subgroupKL P ≤ b * (shannonH (P.convSub P) - shannonH P)

/-- Universal KL sum-sign cap. -/
def IsKLSumCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (P : FinLaw G), subgroupKL P ≤ b * (shannonH (P.convAdd P) - shannonH P)

/-- Combined two-sign KL cap `c_KL(m) ≤ b`. -/
def IsKLCap (m : ℕ) (b : ℝ) : Prop :=
  IsKLDiffCap m b ∧ IsKLSumCap m b

/-- Universal pair penalty cap for sum distance. -/
def IsPairCap (m : ℕ) (b : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], IsTorsion m G →
    ∀ (F : AdmissiblePenalty G) (X Y : FinLaw G),
      (max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) +
       max (penMinSubgroup F - F.val Y) (penMinSubgroup F - F.val Y.neg)) / 2 ≤
        b * ruzsaSum X Y

/-- Universal constant `B(m)` (optimal difference-sign diagonal penalty constant). -/
noncomputable def constB (m : ℕ) : ℝ := sInf {b : ℝ | IsDiffCap m b}

/-- Universal constant `B_+(m)` (optimal sum-sign diagonal penalty constant). -/
noncomputable def constBPlus (m : ℕ) : ℝ := sInf {b : ℝ | IsSumCap m b}

/-- Optimal difference-sign KL constant `c_{KL,-}(m)`. -/
noncomputable def constCKLDiff (m : ℕ) : ℝ := sInf {b : ℝ | IsKLDiffCap m b}

/-- Optimal sum-sign KL constant `c_{KL,+}(m)`. -/
noncomputable def constCKLSum (m : ℕ) : ℝ := sInf {b : ℝ | IsKLSumCap m b}

/-- Combined two-sign universal KL constant `c_KL(m)`. -/
noncomputable def constCKL (m : ℕ) : ℝ := sInf {b : ℝ | IsKLCap m b}

/-- Largest prime divisor of `m` (returns `1` for `m < 2`). -/
def maxPrimeDivisor (m : ℕ) : ℕ :=
  ((Finset.range (m + 1)).filter (fun p => Nat.Prime p ∧ p ∣ m)).sup id

/-- Pointwise sumset `A + A` as a `Finset G`. -/
def sumsetFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun xy => xy.1 + xy.2)

/-- Pointwise difference set `A - A` as a `Finset G`. -/
def diffsetFinset {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun xy => xy.1 - xy.2)

/-- Explicit doubled-binomial lower bound expression from Theorem 2, eq. (1.4). -/
noncomputable def binomialLowerBound (m : ℕ) : ℝ :=
  ((1 / 2) * Real.logb 2 (m : ℝ) - 4) / (1 / 2 + 1 / (m : ℝ) + (2 : ℝ) ^ (1 - (m : ℤ)))

/-- The explicit universal diagonal and KL upper bound `b(m)` from Theorem 1, eq. (1.3). -/
noncomputable def bBound (m : ℕ) : ℝ :=
  if m = 2 then (11 : ℝ) / 2
  else if m = 3 then (133 : ℝ) / 10
  else if m = 4 then 17
  else min (44 * (logCeil m : ℝ))
         (min (16 * (logCeil m : ℝ) + 120)
           (min (12 * (logCeil m : ℝ) + 300) (10 * (logCeil m : ℝ) + 1500)))

/-- Additive character `e_p(t) = exp(2 pi i t / p)` on `ZMod p`. -/
noncomputable def charP (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (p : ℂ))

/-- Standard dot product on `Fin n → ZMod p`. -/
def dotV {p n : ℕ} (x y : Fin n → ZMod p) : ZMod p :=
  ∑ i : Fin n, x i * y i

/-- Discrete multiplicative derivative `Delta_a f(x) = f(x + a) * conj(f(x))`. -/
def deriv {p n : ℕ} (f : (Fin n → ZMod p) → ℂ) (a x : Fin n → ZMod p) : ℂ :=
  f (x + a) * star (f x)

/-- Discrete Fourier coefficient `widehat{g}(k) = N^{-1} ∑_x g(x) e_p(-k · x)`. -/
noncomputable def fourierHat {p n : ℕ} [NeZero p]
    (g : (Fin n → ZMod p) → ℂ) (k : Fin n → ZMod p) : ℂ :=
  (Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
    ∑ x : Fin n → ZMod p, g x * charP p (-dotV k x)

/-- Gowers `U^3` phase-space weight `w(a, k) = |widehat{Delta_a f}(k)|^2`. -/
noncomputable def u3Weight {p n : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℂ) (z : (Fin n → ZMod p) × (Fin n → ZMod p)) : ℝ :=
  ‖fourierHat (deriv f z.1) z.2‖ ^ 2

/-- Gowers `U^3` norm to the 8th power: `N^{-1} ∑_{z ∈ V^2} w(z)^2`. -/
noncomputable def u3Norm8 {p n : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℂ) : ℝ :=
  (Fintype.card (Fin n → ZMod p) : ℝ)⁻¹ *
    ∑ z : (Fin n → ZMod p) × (Fin n → ZMod p), (u3Weight f z) ^ 2

/-- A classical quadratic phase on `Fin n → ZMod p`: `ψ(x) = e_p(q(x))` for a quadratic
    polynomial `q(x) = c_0 + ∑_i l_i x_i + ∑_{i ≤ j} q_{ij} x_i x_j`. -/
def IsClassicalQuadPhase (p n : ℕ) (ψ : (Fin n → ZMod p) → ℂ) : Prop :=
  ∃ (c₀ : ZMod p) (l : Fin n → ZMod p) (q : Fin n → Fin n → ZMod p),
    ∀ x : Fin n → ZMod p,
      ψ x = charP p (c₀ + ∑ i : Fin n, l i * x i +
        ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then q i j * x i * x j else 0)

/-- A fourth-root (non-classical) quadratic phase on `Fin n → ZMod 2`:
    `ψ(x) = i^{∑_j d_j x_j} * (-1)^{c_0 + ∑_i l_i x_i + ∑_{i < j} q_{ij} x_i x_j}`. -/
def IsFourthRootQuadPhase (n : ℕ) (ψ : (Fin n → ZMod 2) → ℂ) : Prop :=
  ∃ (c₀ : ZMod 2) (d l : Fin n → ZMod 2) (q : Fin n → Fin n → ZMod 2),
    ∀ x : Fin n → ZMod 2,
      ψ x = Complex.I ^ (∑ i : Fin n, (d i).val * (x i).val) *
        charP 2 (c₀ + ∑ i : Fin n, l i * x i +
          ∑ i : Fin n, ∑ j : Fin n, if i < j then q i j * x i * x j else 0)

/-- The set of additive quadruples `((x, y), (x', y')) ∈ A^4` with `x + y = x' + y'`. -/
def additiveEnergyQuad {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    Finset ((G × G) × (G × G)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)

/-- Additive energy `E(A) = |{(x, y, x', y') ∈ A^4 : x + y = x' + y'}|`. -/
def additiveEnergy {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ :=
  (additiveEnergyQuad A).card

end PFRShear.Spec

open PFRShear.Spec Filter

set_option warn.sorry false

/-- Theorem 1 (Universal diagonal, pair, and KL bounds): For every `m ≥ 2`,
`B(m), B_+(m), c_KL(m) ≤ b(m)` (in particular `b(2) = 11/2`, `b(3) = 133/10`, `b(4) = 17`,
and `min(44 L, 16 L + 120, 12 L + 300, 10 L + 1500)` for `m ≥ 5`). Moreover, the universal
pair and KL constants satisfy `44 L` for all `m ≥ 2`, `6 L` for all sufficiently large `m`,
and `(27 / 5) L` whenever `(27 / 5) L ≥ 2^2060`. -/
theorem bounded_torsion_pfr_universal_bounds :
    (∀ m : ℕ, 2 ≤ m →
      IsDiffCap m (bBound m) ∧ IsSumCap m (bBound m) ∧ IsKLCap m (bBound m) ∧
      constB m ≤ bBound m ∧ constBPlus m ≤ bBound m ∧ constCKL m ≤ bBound m) ∧
    (∀ m : ℕ, 2 ≤ m →
      IsPairCap m (44 * (logCeil m : ℝ)) ∧
      constB m ≤ 44 * (logCeil m : ℝ) ∧
      constBPlus m ≤ 44 * (logCeil m : ℝ) ∧
      constCKL m ≤ 44 * (logCeil m : ℝ)) ∧
    (∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
      2 ≤ m ∧
      IsPairCap m (6 * (logCeil m : ℝ)) ∧
      constB m ≤ 6 * (logCeil m : ℝ) ∧
      constBPlus m ≤ 6 * (logCeil m : ℝ) ∧
      constCKL m ≤ 6 * (logCeil m : ℝ)) ∧
    (∀ m : ℕ, 2 ≤ m → (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) →
      IsPairCap m ((27 : ℝ) / 5 * (logCeil m : ℝ)) ∧
      constB m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) ∧
      constBPlus m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ) ∧
      constCKL m ≤ (27 : ℝ) / 5 * (logCeil m : ℝ)) := by sorry

/-- Theorem 1 (Subgroup covering): For every `m ≥ 2`, every finite abelian `m`-torsion group `G`,
and every nonempty `A ⊆ G` with `|A - A| ≤ K |A|` (or `|A + A| ≤ K |A|`), `A` is covered by at
most `p_max(m) * K^{1 + b(m)}` cosets of a subgroup `H ≤ G` with `|H| ≤ |A|`, yielding
`3 K^{143/10}` for `m = 3` and `2 K^{18}` for `m = 4`. -/
theorem bounded_torsion_pfr_covering :
    (∀ {m : ℕ} (_hm : 2 ≤ m) {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion m G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + bBound m)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ (maxPrimeDivisor m : ℝ) * K ^ (1 + bBound m))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion 3 G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 3 * K ^ ((143 : ℝ) / 10)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 3 * K ^ ((143 : ℝ) / 10))) ∧
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
        (_ht : IsTorsion 4 G) (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
      (((diffsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 2 * K ^ (18 : ℝ)) ∧
      (((sumsetFinset A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ (H : AddSubgroup G) (T : Finset G),
          Nat.card ↥H ≤ A.card ∧
          A ⊆ T.biUnion (fun t => (subgroupFinset H).image (fun h => t + h)) ∧
          (T.card : ℝ) ≤ 2 * K ^ (18 : ℝ))) := by sorry

/-- Theorem 2 (Doubled universal lower bound, type-class equality, and binary witnesses):
For every `m ≥ 2`, `B(m), B_+(m), c_KL(m) ≥ binomialLowerBound m = log_2 m - 8 - o(1)`,
pinning the asymptotic ratio in `[1, 27 / 5]`; exact type-class equality holds for every
`m ≥ 2` (`c_{KL,-}(m) = B(m)`, `c_{KL,+}(m) = B_+(m)`, `c_KL(m) = max(B(m), B_+(m))`);
and in characteristic two `B(2), B_+(2), c_KL(2) > 6 / 5` with an explicit one-law witness
above `117 / 100`. -/
theorem bounded_torsion_pfr_lower_and_type_class :
    (∀ m : ℕ, 2 ≤ m →
      binomialLowerBound m ≤ constB m ∧
      binomialLowerBound m ≤ constBPlus m ∧
      binomialLowerBound m ≤ constCKL m) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m - (Real.logb 2 (m : ℝ) - 8)) atTop (nhds 0) ∧
    Tendsto (fun m : ℕ => binomialLowerBound m / Real.logb 2 (m : ℝ)) atTop (nhds 1) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constB m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constBPlus m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    ((1 : ℝ) ≤ liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     liminf (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤
       limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ∧
     limsup (fun m : ℕ => constCKL m / Real.logb 2 (m : ℝ)) atTop ≤ (27 : ℝ) / 5) ∧
    (∀ m : ℕ, 2 ≤ m →
      constCKLDiff m = constB m ∧
      constCKLSum m = constBPlus m ∧
      constCKL m = max (constB m) (constBPlus m)) ∧
    ((6 / 5 : ℝ) < constB 2 ∧ (6 / 5 : ℝ) < constBPlus 2 ∧ (6 / 5 : ℝ) < constCKL 2 ∧
     ∃ X : FinLaw (ZMod 2),
       (∀ H : AddSubgroup (ZMod 2),
         (117 / 100 : ℝ) * ruzsaDiff X X < ruzsaDiff X (FinLaw.uniformSubgroup H)) ∧
       (∀ H : AddSubgroup (ZMod 2),
         (117 / 50 : ℝ) * ruzsaDiff X X < 2 * ruzsaDiff X (FinLaw.uniformSubgroup H))) := by sorry

/-- Theorem 3 (Weighted-triangle `U^3(F_p^n)` inverse theorem): Direct correlation bounds
against classical and fourth-root quadratic phases without subset-BSG passage, including
`16 + 24 b(p)` for general primes `p`, `1676 / 5 = 335.2` for `p = 3`, uniform `16 + 1056 L`
and asymptotic `16 + (648 / 5) L` for odd primes, and sharpened binary cyclic bounds `632 / 5`
(fourth-root) and `1269 / 10` (classical for `η ≤ 1 / 2`). -/
theorem weighted_triangle_u3_inverse :
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        (if p = 2 then (Real.sqrt 2)⁻¹ else 1) * η ^ (16 + 24 * bBound p) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 3) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 3) → ℂ,
        IsClassicalQuadPhase 3 n ψ ∧
        η ^ ((1676 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 3) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 3, f x * star (ψ x)‖) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (_hp : p ≠ 2) (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        η ^ (16 + 1056 * (logCeil p : ℝ)) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {p n : ℕ} [Fact (Nat.Prime p)] (_hp : p ≠ 2)
        (_hlarge : (2 : ℝ) ^ 2060 ≤ (27 : ℝ) / 5 * (logCeil p : ℝ))
        (f : (Fin n → ZMod p) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod p) → ℂ,
        IsClassicalQuadPhase p n ψ ∧
        η ^ (16 + (648 : ℝ) / 5 * (logCeil p : ℝ)) ≤
          ‖(Fintype.card (Fin n → ZMod p) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod p, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsFourthRootQuadPhase n ψ ∧
        η ^ ((632 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη1 : η ≤ 1)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        (Real.sqrt 2)⁻¹ * η ^ ((632 : ℝ) / 5) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) ∧
    (∀ {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
        (_hf : ∀ x, ‖f x‖ ≤ 1) {η : ℝ} (_hη0 : 0 < η) (_hη_half : η ≤ 1 / 2)
        (_hu3 : η ^ 8 ≤ u3Norm8 f),
      ∃ ψ : (Fin n → ZMod 2) → ℂ,
        IsClassicalQuadPhase 2 n ψ ∧
        η ^ ((1269 : ℝ) / 10) ≤
          ‖(Fintype.card (Fin n → ZMod 2) : ℂ)⁻¹ *
            ∑ x : Fin n → ZMod 2, f x * star (ψ x)‖) := by sorry

/-- Theorem 3 (Energy-to-subgroup bounds): If a nonempty set `A` in an `m`-torsion group has
additive energy `E(A) ≥ |A|^3 / K`, then some coset `x + V` of a subgroup `V ≤ G` meets `A`
in `m_* > 0` points with `|A| |V| / m_*^2 ≤ K^γ`, where `γ = 9` for `m = 2` and `γ = 2 b` for
any difference cap `IsDiffCap m b` with `b ≥ 1`. -/
theorem energy_to_subgroup_bounds :
    (∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion 2 G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (9 : ℝ)) ∧
    (∀ {m : ℕ} {b : ℝ} (_hb : IsDiffCap m b) (_hb1 : 1 ≤ b)
        {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (_ht : IsTorsion m G)
        (A : Finset G) (_hA : A.Nonempty) {K : ℝ} (_hK : 0 < K)
        (_hE : (A.card : ℝ) ^ 3 / K ≤ (additiveEnergy A : ℝ)),
      ∃ (V : AddSubgroup G) (x : G),
        0 < (A.filter (fun g => g - x ∈ subgroupFinset V)).card ∧
        (A.card : ℝ) * (Nat.card ↥V : ℝ) /
            ((A.filter (fun g => g - x ∈ subgroupFinset V)).card : ℝ) ^ 2 ≤
          K ^ (2 * b)) := by sorry
