module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic

/-!
# 1D Disordered Asymmetric Glauber Model and Spin-Moment Stationarity

Literal definition of the 1D disordered asymmetric Glauber chain on `Fin L → Bool`
(Arvind Ayyer, J. Stat. Mech. 2011 P02034, Section 2) with virtual left boundary
`η_0 = false`, site-dependent alignment rates `α_i` and anti-alignment rates `β_i`,
the exact generator matrix `M_L`, spin-moment stationarity recurrence Eq. (1),
inverse Hadamard transform Eq. (2), and algebraic existence and uniqueness of the
rational stationary distribution `v_L` over `FractionRing (MvPolynomial (Fin (2 * L)) ℤ)`.
-/

@[expose] public section

namespace AyyerGlauber

noncomputable section

/-- Polynomial ring `ℤ[α_1, ..., α_L, β_1, ..., β_L]` indexed by `Fin (2 * L)`. -/
abbrev RatePoly (L : ℕ) := MvPolynomial (Fin (2 * L)) ℤ

/-- Fraction field `Frac(ℤ[α_1, ..., α_L, β_1, ..., β_L])`. -/
abbrev RateField (L : ℕ) := FractionRing (RatePoly L)

/-- Index of `α_i` in `Fin (2 * L)`. -/
def αIdx {L : ℕ} (i : Fin L) : Fin (2 * L) := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_left L Nat.two_pos)⟩

/-- Index of `β_i` in `Fin (2 * L)`. -/
def βIdx {L : ℕ} (i : Fin L) : Fin (2 * L) := ⟨L + i.val, Nat.two_mul L ▸ Nat.add_lt_add_left i.isLt L⟩

lemma αIdx_injective (L : ℕ) : Function.Injective (@αIdx L) := by
  intro i j h
  have hv : (αIdx i).val = (αIdx j).val := congrArg Fin.val h
  exact Fin.ext hv

lemma βIdx_injective (L : ℕ) : Function.Injective (@βIdx L) := by
  intro i j h
  have hv : L + i.val = L + j.val := congrArg Fin.val h
  exact Fin.ext (by omega)

lemma αIdx_ne_βIdx {L : ℕ} (i j : Fin L) : αIdx i ≠ βIdx j := by
  intro h
  have hv : i.val = L + j.val := congrArg Fin.val h
  omega

/-- Variable `α_i` in `RatePoly L`. -/
def αPoly (L : ℕ) (i : Fin L) : RatePoly L := MvPolynomial.X (αIdx i)

/-- Variable `β_i` in `RatePoly L`. -/
def βPoly (L : ℕ) (i : Fin L) : RatePoly L := MvPolynomial.X (βIdx i)

/-- Sum rate `s_i = α_i + β_i` in `RatePoly L`. -/
def sPoly (L : ℕ) (i : Fin L) : RatePoly L := αPoly L i + βPoly L i

/-- Difference rate `d_i = α_i - β_i` in `RatePoly L`. -/
def dPoly (L : ℕ) (i : Fin L) : RatePoly L := αPoly L i - βPoly L i

/-- Subset sum `s(S) = ∑_{i ∈ S} s_i` in `RatePoly L`. -/
def sSumPoly (L : ℕ) (S : Finset (Fin L)) : RatePoly L := ∑ i ∈ S, sPoly L i

/-- Unordered pairs `(i, j)` with `i < j` in `Fin L`. -/
def pairFinset (L : ℕ) : Finset (Fin L × Fin L) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2)

/-- Proposed normalization factor `Z_L = ∏_i (α_i + β_i) ∏_{i < j} (α_i + β_i + α_j + β_j)`. -/
def partitionPoly (L : ℕ) : RatePoly L :=
  (∏ i : Fin L, sPoly L i) * ∏ p ∈ pairFinset L, (sPoly L p.1 + sPoly L p.2)

/-- Image of `α_i` in `RateField L`. -/
def αFrac (L : ℕ) (i : Fin L) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (αPoly L i)

/-- Image of `β_i` in `RateField L`. -/
def βFrac (L : ℕ) (i : Fin L) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (βPoly L i)

/-- Image of `s_i` in `RateField L`. -/
def sFrac (L : ℕ) (i : Fin L) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (sPoly L i)

/-- Image of `d_i` in `RateField L`. -/
def dFrac (L : ℕ) (i : Fin L) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (dPoly L i)

/-- Image of `s(S)` in `RateField L`. -/
def sSumFrac (L : ℕ) (S : Finset (Fin L)) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (sSumPoly L S)

lemma sFrac_eq (L : ℕ) (i : Fin L) : sFrac L i = αFrac L i + βFrac L i := by
  simp [sFrac, αFrac, βFrac, sPoly]

lemma dFrac_eq (L : ℕ) (i : Fin L) : dFrac L i = αFrac L i - βFrac L i := by
  simp [dFrac, αFrac, βFrac, dPoly]

lemma sSumFrac_eq (L : ℕ) (S : Finset (Fin L)) : sSumFrac L S = ∑ i ∈ S, sFrac L i := by
  simp [sSumFrac, sFrac, sSumPoly]

lemma coeff_sSumPoly_αIdx (L : ℕ) (S : Finset (Fin L)) (i₀ : Fin L) (hi₀ : i₀ ∈ S) :
    (sSumPoly L S).coeff (Finsupp.single (αIdx i₀) 1) = 1 := by
  rw [sSumPoly, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i₀]
  · simp [sPoly, αPoly, βPoly, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff,
      (αIdx_ne_βIdx i₀ i₀).symm]
  · intro i _ hne
    have h1 : αIdx i ≠ αIdx i₀ := fun h => hne (αIdx_injective L h)
    have h2 : βIdx i ≠ αIdx i₀ := (αIdx_ne_βIdx i₀ i).symm
    simp [sPoly, αPoly, βPoly, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, h1, h2]
  · intro h; exact absurd hi₀ h

lemma sSumPoly_ne_zero (L : ℕ) {S : Finset (Fin L)} (hS : S.Nonempty) :
    sSumPoly L S ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hS
  intro hzero
  have h1 := coeff_sSumPoly_αIdx L S i₀ hi₀
  rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  norm_num at h1

lemma sSumFrac_ne_zero (L : ℕ) {S : Finset (Fin L)} (hS : S.Nonempty) :
    sSumFrac L S ≠ 0 := by
  intro h
  apply sSumPoly_ne_zero L hS
  exact (IsFractionRing.injective (RatePoly L) (RateField L)) (by simpa [sSumFrac] using h)

-- ============================================================================
-- 1. Configurations, Transition Rates, and Generator Matrix
-- ============================================================================

/-- Spin configuration on a chain of length `L`. `false` represents `0` and `true` represents `1`. -/
abbrev Config (L : ℕ) := Fin L → Bool

/-- Left-neighbor spin `η_{i-1}` with fixed virtual boundary `η_0 = false`. -/
def leftSpin {L : ℕ} (η : Config L) (i : Fin L) : Bool :=
  if i.val = 0 then false else η ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

/-- Flipping the spin at site `i`. -/
def flipSite {L : ℕ} (η : Config L) (i : Fin L) : Config L :=
  Function.update η i (! η i)

lemma flipSite_self {L : ℕ} (η : Config L) (i : Fin L) :
    flipSite η i i = ! η i := by
  simp [flipSite]

lemma flipSite_of_ne {L : ℕ} (η : Config L) {i j : Fin L} (h : j ≠ i) :
    flipSite η i j = η j := by
  simp [flipSite, h]

lemma flipSite_invol {L : ℕ} (η : Config L) (i : Fin L) :
    flipSite (flipSite η i) i = η := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipSite]
  · simp [flipSite, h]

lemma flipSite_ne_self {L : ℕ} (η : Config L) (i : Fin L) :
    flipSite η i ≠ η := by
  intro h
  have hi : flipSite η i i = η i := congrFun h i
  rw [flipSite_self] at hi
  cases η i <;> simp at hi

lemma flipSite_eq_iff {L : ℕ} (η τ : Config L) (i : Fin L) :
    flipSite τ i = η ↔ τ = flipSite η i := by
  constructor
  · intro h; subst h; exact (flipSite_invol τ i).symm
  · intro h; subst h; exact flipSite_invol η i

/-- Flip rate at site `i` from configuration `η` in `RatePoly L`:
`α_i` when `η_i ≠ η_{i-1}` (aligning), `β_i` when `η_i = η_{i-1}` (anti-aligning). -/
def flipRatePoly (L : ℕ) (η : Config L) (i : Fin L) : RatePoly L :=
  if η i ≠ leftSpin η i then αPoly L i else βPoly L i

/-- Flip rate at site `i` from configuration `η` in `RateField L`. -/
def flipRate (L : ℕ) (η : Config L) (i : Fin L) : RateField L :=
  algebraMap (RatePoly L) (RateField L) (flipRatePoly L η i)

/-- Column-stochastic continuous-time Markov generator matrix `M_L` for general flip rates:
entry `(η, τ)` is the transition rate `τ → η` for `η ≠ τ`, and `-∑_i rate(η, i)` on the diagonal. -/
def generatorMatrixR {R : Type*} [CommRing R] {L : ℕ}
    (rate : Config L → Fin L → R) : Matrix (Config L) (Config L) R :=
  fun η τ =>
    if η = τ then -(∑ i : Fin L, rate τ i)
    else ∑ i : Fin L, if flipSite τ i = η then rate τ i else 0

/-- Adjoint generator action `(L f)(η) = ∑_i rate(η, i) (f(flipSite η i) - f(η))` on observables. -/
def generatorActionR {R : Type*} [CommRing R] {L : ℕ}
    (rate : Config L → Fin L → R) (f : Config L → R) (η : Config L) : R :=
  ∑ i : Fin L, rate η i * (f (flipSite η i) - f η)

/-- Polynomial generator matrix `M_L` over `RatePoly L`. -/
def generatorMatrixPoly (L : ℕ) : Matrix (Config L) (Config L) (RatePoly L) :=
  generatorMatrixR (flipRatePoly L)

/-- Rational generator matrix `M_L` over `RateField L`. -/
def generatorMatrix (L : ℕ) : Matrix (Config L) (Config L) (RateField L) :=
  generatorMatrixR (flipRate L)

lemma generatorMatrix_eq_map (L : ℕ) :
    generatorMatrix L = (generatorMatrixPoly L).map (algebraMap (RatePoly L) (RateField L)) := by
  ext η τ
  by_cases h : η = τ
  · simp [generatorMatrix, generatorMatrixPoly, generatorMatrixR, flipRate, h]
  · simp [generatorMatrix, generatorMatrixPoly, generatorMatrixR, flipRate, h, apply_ite]

lemma generatorMatrixR_mulVec {R : Type*} [CommRing R] {L : ℕ}
    (rate : Config L → Fin L → R) (v : Config L → R) (η : Config L) :
    (generatorMatrixR rate).mulVec v η =
      ∑ i : Fin L, (rate (flipSite η i) i * v (flipSite η i) - rate η i * v η) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit :
      (∑ τ : Config L, generatorMatrixR rate η τ * v τ) =
        generatorMatrixR rate η η * v η +
          ∑ τ ∈ Finset.univ.erase η, generatorMatrixR rate η τ * v τ := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ => generatorMatrixR rate η τ * v τ)
      (Finset.mem_univ η)]
  rw [hsplit]
  have hdiag : generatorMatrixR rate η η * v η = -(∑ i : Fin L, rate η i * v η) := by
    simp [generatorMatrixR, Finset.sum_mul]
  have hoff :
      (∑ τ ∈ Finset.univ.erase η, generatorMatrixR rate η τ * v τ) =
        ∑ i : Fin L, rate (flipSite η i) i * v (flipSite η i) := by
    have h1 :
        (∑ τ ∈ Finset.univ.erase η, generatorMatrixR rate η τ * v τ) =
          ∑ τ ∈ Finset.univ.erase η,
            ∑ i : Fin L, (if flipSite τ i = η then rate τ i * v τ else 0) := by
      refine Finset.sum_congr rfl ?_
      intro τ hτ
      have hne : η ≠ τ := (Finset.ne_of_mem_erase hτ).symm
      simp [generatorMatrixR, hne, Finset.sum_mul]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single (flipSite η i)]
    · simp [flipSite_invol]
    · intro τ _ hne
      have hnot : flipSite τ i ≠ η := by
        intro heq
        exact hne ((flipSite_eq_iff η τ i).mp heq)
      simp [hnot]
    · intro hmem
      exfalso
      apply hmem
      exact Finset.mem_erase.mpr ⟨flipSite_ne_self η i, Finset.mem_univ _⟩
  rw [hdiag, hoff, Finset.sum_sub_distrib]
  ring

/-- Adjoint identity connecting the master equation `M_L v` to the observable generator `L f`. -/
lemma sum_mul_generatorMatrixR_mulVec {R : Type*} [CommRing R] {L : ℕ}
    (rate : Config L → Fin L → R) (f v : Config L → R) :
    (∑ η : Config L, f η * (generatorMatrixR rate).mulVec v η) =
      ∑ η : Config L, generatorActionR rate f η * v η := by
  calc
    (∑ η : Config L, f η * (generatorMatrixR rate).mulVec v η)
        = ∑ η : Config L,
            ∑ i : Fin L, (f η * (rate (flipSite η i) i * v (flipSite η i)) -
              f η * (rate η i * v η)) := by
          refine Finset.sum_congr rfl ?_
          intro η _
          rw [generatorMatrixR_mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _; ring
    _ = ∑ i : Fin L,
          ∑ η : Config L, (f η * (rate (flipSite η i) i * v (flipSite η i)) -
            f η * (rate η i * v η)) := Finset.sum_comm
    _ = ∑ i : Fin L,
          ∑ η : Config L, (rate η i * (f (flipSite η i) - f η) * v η) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_sub_distrib]
          have hbij :
              (∑ η : Config L, f η * (rate (flipSite η i) i * v (flipSite η i))) =
                ∑ η : Config L, f (flipSite η i) * (rate η i * v η) := by
            let e : Config L ≃ Config L :=
              ⟨fun η => flipSite η i, fun η => flipSite η i,
                fun η => flipSite_invol η i, fun η => flipSite_invol η i⟩
            refine Fintype.sum_equiv e _ _ ?_
            intro η
            change f η * (rate (flipSite η i) i * v (flipSite η i)) =
              f (flipSite (flipSite η i) i) * (rate (flipSite η i) i * v (flipSite η i))
            rw [flipSite_invol]
          rw [hbij, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro η _; ring
    _ = ∑ η : Config L, generatorActionR rate f η * v η := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro η _
          simp [generatorActionR, Finset.sum_mul]

-- ============================================================================
-- 2. Spin Characters, Hadamard Orthogonality, and Inverse Transform
-- ============================================================================

/-- Spin value `σ(false) = 1`, `σ(true) = -1`. -/
def spinSign {R : Type*} [CommRing R] (b : Bool) : R :=
  if b then -1 else 1

/-- Character product `∏_{i ∈ S} (-1)^{η_i}`. -/
def spinProd {R : Type*} [CommRing R] {L : ℕ} (S : Finset (Fin L)) (η : Config L) : R :=
  ∏ i ∈ S, spinSign (η i)

/-- Spin moment `W(S) = ∑_η (∏_{i ∈ S} (-1)^{η_i}) v(η)`. -/
def spinMoment {R : Type*} [CommRing R] {L : ℕ}
    (v : Config L → R) (S : Finset (Fin L)) : R :=
  ∑ η : Config L, spinProd S η * v η

lemma spinSign_sq {R : Type*} [CommRing R] (b : Bool) :
    spinSign (R := R) b * spinSign b = 1 := by
  cases b <;> simp [spinSign]

lemma spinSign_not {R : Type*} [CommRing R] (b : Bool) :
    spinSign (R := R) (! b) = - spinSign b := by
  cases b <;> simp [spinSign]

lemma spinSign_xor {R : Type*} [CommRing R] (a b : Bool) :
    spinSign (R := R) (xor a b) = spinSign a * spinSign b := by
  cases a <;> cases b <;> simp [spinSign]

lemma spinProd_empty {R : Type*} [CommRing R] {L : ℕ} (η : Config L) :
    spinProd (R := R) (∅ : Finset (Fin L)) η = 1 := by
  simp [spinProd]

lemma spinMoment_empty {R : Type*} [CommRing R] {L : ℕ} (v : Config L → R) :
    spinMoment v ∅ = ∑ η : Config L, v η := by
  simp [spinMoment, spinProd_empty]

lemma spinProd_mul_spinProd_right {R : Type*} [CommRing R] {L : ℕ}
    (S : Finset (Fin L)) (η τ : Config L) :
    spinProd (R := R) S η * spinProd S τ = spinProd S (fun i => xor (η i) (τ i)) := by
  rw [spinProd, spinProd, spinProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  exact (spinSign_xor (η i) (τ i)).symm

lemma spinProd_mul_spinProd_left {R : Type*} [CommRing R] {L : ℕ}
    (S T : Finset (Fin L)) (η : Config L) :
    spinProd (R := R) S η * spinProd T η = spinProd (symmDiff S T) η := by
  classical
  have h1 :
      spinProd (R := R) S η =
        ∏ i : Fin L, if i ∈ S then spinSign (η i) else 1 := by
    simp [spinProd]
  have h2 :
      spinProd (R := R) T η =
        ∏ i : Fin L, if i ∈ T then spinSign (η i) else 1 := by
    simp [spinProd]
  have h3 :
      spinProd (R := R) (symmDiff S T) η =
        ∏ i : Fin L, if i ∈ symmDiff S T then spinSign (η i) else 1 := by
    simp [spinProd]
  rw [h1, h2, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [Finset.mem_symmDiff, hS, hT, spinSign_sq]

lemma sum_spinProd_config {R : Type*} [CommRing R] {L : ℕ} (S : Finset (Fin L)) :
    (∑ η : Config L, spinProd (R := R) S η) = if S = ∅ then (2 : R) ^ L else 0 := by
  classical
  have hprod :
      (∑ η : Config L, spinProd (R := R) S η) =
        ∏ i : Fin L, ∑ b : Bool, (if i ∈ S then spinSign (R := R) b else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl ?_
    intro η _
    simp [spinProd]
  rw [hprod]
  have hterm : ∀ i : Fin L,
      (∑ b : Bool, (if i ∈ S then spinSign (R := R) b else 1)) =
        if i ∈ S then 0 else 2 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi, spinSign]
    · simp [hi, one_add_one_eq_two]
  simp_rw [hterm]
  by_cases hS : S = ∅
  · subst hS
    simp
  · rw [ite_eq_right hS]
    obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma sum_spinProd_subset {R : Type*} [CommRing R] {L : ℕ} (η : Config L) :
    (∑ S : Finset (Fin L), spinProd (R := R) S η) =
      if η = (fun _ => false) then (2 : R) ^ L else 0 := by
  classical
  have hprod :
      (∏ i : Fin L, (spinSign (R := R) (η i) + 1)) =
        ∑ S : Finset (Fin L), spinProd (R := R) S η := by
    rw [Fintype.prod_add]
    refine Finset.sum_congr rfl ?_
    intro S _
    simp [spinProd]
  rw [← hprod]
  by_cases hη : η = (fun _ => false)
  · subst hη
    rw [ite_eq_left rfl]
    have h2 : spinSign (R := R) false + 1 = 2 := by
      simp [spinSign, one_add_one_eq_two]
    simp [h2]
  · rw [ite_eq_right hη]
    have hex : ∃ i : Fin L, η i = true := by
      by_contra hall
      push Not at hall
      apply hη
      funext i
      cases h : η i
      · rfl
      · exact absurd h (hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, spinSign])

/-- Exact inverse Hadamard transform Eq. (2): `2^L v(η) = ∑_S (-1)^{∑_{i ∈ S} η_i} W(S)`. -/
theorem hadamard_inversion {R : Type*} [CommRing R] {L : ℕ}
    (v : Config L → R) (η : Config L) :
    (∑ S : Finset (Fin L), spinProd S η * spinMoment v S) = (2 : R) ^ L * v η := by
  calc
    (∑ S : Finset (Fin L), spinProd S η * spinMoment v S)
        = ∑ τ : Config L, (∑ S : Finset (Fin L), spinProd S η * spinProd S τ) * v τ := by
          simp_rw [spinMoment, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro τ _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro S _; ring
    _ = ∑ τ : Config L, (if (fun i => xor (η i) (τ i)) = (fun _ => false)
          then (2 : R) ^ L else 0) * v τ := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          simp_rw [spinProd_mul_spinProd_right]
          rw [sum_spinProd_subset]
    _ = (2 : R) ^ L * v η := by
          rw [Finset.sum_eq_single η]
          · simp
          · intro τ _ hne
            have hx : (fun i => xor (η i) (τ i)) ≠ (fun _ => false) := by
              intro heq
              apply hne
              funext i
              have hi := congrFun heq i
              cases h1 : η i <;> cases h2 : τ i <;> simp [h1, h2] at hi ⊢
            simp [hx]
          · intro h; exact absurd (Finset.mem_univ η) h

/-- Forward Hadamard transform identity:
`∑_η spinProd S η * (∑_T spinProd T η * W T) = 2^L * W S`. -/
theorem hadamard_forward {R : Type*} [CommRing R] {L : ℕ}
    (W : Finset (Fin L) → R) (S : Finset (Fin L)) :
    (∑ η : Config L, spinProd S η * ∑ T : Finset (Fin L), spinProd T η * W T) =
      (2 : R) ^ L * W S := by
  calc
    (∑ η : Config L, spinProd S η * ∑ T : Finset (Fin L), spinProd T η * W T)
        = ∑ T : Finset (Fin L), (∑ η : Config L, spinProd S η * spinProd T η) * W T := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro T _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro η _; ring
    _ = ∑ T : Finset (Fin L), (if symmDiff S T = ∅ then (2 : R) ^ L else 0) * W T := by
          refine Finset.sum_congr rfl ?_
          intro T _
          simp_rw [spinProd_mul_spinProd_left]
          rw [sum_spinProd_config]
    _ = (2 : R) ^ L * W S := by
          rw [Finset.sum_eq_single S]
          · simp
          · intro T _ hne
            have hsd : symmDiff S T ≠ ∅ := by
              intro h
              exact hne (symmDiff_eq_bot.mp h).symm
            simp [hsd]
          · intro h; exact absurd (Finset.mem_univ S) h

-- ============================================================================
-- 3. Spin-Moment Stationarity Recurrence Eq. (1) and Uniqueness of v_L
-- ============================================================================

/-- Lowering site `i ∈ S` in Eq. (1): removes `i`, multiplies by `σ_{i-1}`,
deleting site `0` and canceling repeated sites in pairs. -/
def lowerSubset {L : ℕ} (S : Finset (Fin L)) (i : Fin L) : Finset (Fin L) :=
  if h : i.val = 0 then S.erase i
  else
    let pred : Fin L := ⟨i.val - 1, by omega⟩
    if pred ∈ S then (S.erase i).erase pred else insert pred (S.erase i)

/-- Strictly decreasing weight `∑_{i ∈ S} (i.val + 1)` for induction on subsets. -/
def subsetWeight {L : ℕ} (S : Finset (Fin L)) : ℕ :=
  ∑ i ∈ S, (i.val + 1)

lemma subsetWeight_lowerSubset_lt {L : ℕ} {S : Finset (Fin L)} {i : Fin L} (hi : i ∈ S) :
    subsetWeight (lowerSubset S i) < subsetWeight S := by
  unfold lowerSubset subsetWeight
  have herase : ∑ j ∈ S.erase i, (j.val + 1) + (i.val + 1) = ∑ j ∈ S, (j.val + 1) :=
    Finset.sum_erase_add S (fun j : Fin L => j.val + 1) hi
  by_cases h0 : i.val = 0
  · simp only [dite_eq_left h0]
    omega
  · simp only [dite_eq_right h0]
    let pred : Fin L := ⟨i.val - 1, by omega⟩
    change ∑ j ∈ (if pred ∈ S then (S.erase i).erase pred else insert pred (S.erase i)),
        (j.val + 1) < ∑ j ∈ S, (j.val + 1)
    by_cases hpred : pred ∈ S
    · rw [ite_eq_left hpred]
      have hpred_ne : pred ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp [pred] at this; omega
      have hmem : pred ∈ S.erase i := Finset.mem_erase.mpr ⟨hpred_ne, hpred⟩
      have h2 := Finset.sum_erase_add (S.erase i) (fun j : Fin L => j.val + 1) hmem
      omega
    · rw [ite_eq_right hpred]
      have hnot : pred ∉ S.erase i := fun h => hpred (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hnot]
      have hval : pred.val = i.val - 1 := rfl
      omega

lemma two_mul_flipRatePoly (L : ℕ) (η : Config L) (i : Fin L) :
    2 * flipRatePoly L η i =
      sPoly L i - dPoly L i * spinSign (leftSpin η i) * spinSign (η i) := by
  unfold flipRatePoly sPoly dPoly
  cases η i <;> cases leftSpin η i <;> simp [spinSign] <;> ring

lemma spinProd_flipSite {R : Type*} [CommRing R] {L : ℕ}
    (S : Finset (Fin L)) (η : Config L) (i : Fin L) :
    spinProd (R := R) S (flipSite η i) - spinProd S η =
      if i ∈ S then (-2 : R) * spinProd S η else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hprod : spinProd (R := R) S (flipSite η i) = - spinProd S η := by
      unfold spinProd
      rw [← Finset.mul_prod_erase S _ hi, ← Finset.mul_prod_erase S _ hi]
      rw [flipSite_self, spinSign_not]
      have hrest :
          ∏ j ∈ S.erase i, spinSign (R := R) (flipSite η i j) =
            ∏ j ∈ S.erase i, spinSign (η j) := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        rw [flipSite_of_ne η (Finset.ne_of_mem_erase hj)]
      rw [hrest]; ring
    rw [hprod]; ring
  · rw [ite_eq_right hi]
    have hprod : spinProd (R := R) S (flipSite η i) = spinProd S η := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      rw [flipSite_of_ne η hne]
    rw [hprod, sub_self]

lemma spinSign_leftSpin_mul_spinProd {R : Type*} [CommRing R] {L : ℕ}
    {S : Finset (Fin L)} {i : Fin L} (hi : i ∈ S) (η : Config L) :
    spinSign (R := R) (leftSpin η i) * spinSign (η i) * spinProd S η =
      spinProd (lowerSubset S i) η := by
  have h1 : spinSign (R := R) (η i) * spinProd S η = spinProd (S.erase i) η := by
    unfold spinProd
    rw [← Finset.mul_prod_erase S _ hi, ← mul_assoc, spinSign_sq, one_mul]
  rw [mul_assoc, h1]
  unfold lowerSubset leftSpin
  by_cases h0 : i.val = 0
  · simp [h0, spinSign]
  · simp only [dite_eq_right h0, ite_eq_right h0]
    let pred : Fin L := ⟨i.val - 1, by omega⟩
    change spinSign (R := R) (η pred) * spinProd (S.erase i) η =
      spinProd (if pred ∈ S then (S.erase i).erase pred else insert pred (S.erase i)) η
    by_cases hpred : pred ∈ S
    · rw [ite_eq_left hpred]
      have hpred_ne : pred ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp [pred] at this; omega
      have hmem : pred ∈ S.erase i := Finset.mem_erase.mpr ⟨hpred_ne, hpred⟩
      unfold spinProd
      rw [← Finset.mul_prod_erase (S.erase i) _ hmem, ← mul_assoc, spinSign_sq, one_mul]
    · rw [ite_eq_right hpred]
      have hnot : pred ∉ S.erase i := fun h => hpred (Finset.mem_of_mem_erase h)
      unfold spinProd
      rw [Finset.prod_insert hnot]

/-- Exact action of the polynomial generator on a spin character `spinProd S`. -/
lemma generatorActionPoly_spinProd (L : ℕ) (S : Finset (Fin L)) (η : Config L) :
    generatorActionR (flipRatePoly L) (spinProd S) η =
      -(sSumPoly L S) * spinProd S η +
        ∑ i ∈ S, dPoly L i * spinProd (lowerSubset S i) η := by
  unfold generatorActionR
  have hsum :
      (∑ i : Fin L, flipRatePoly L η i * (spinProd S (flipSite η i) - spinProd S η)) =
        ∑ i ∈ S, flipRatePoly L η i * ((-2 : RatePoly L) * spinProd S η) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      rw [spinProd_flipSite, ite_eq_left hi]
    · intro i _ hi
      rw [spinProd_flipSite, ite_eq_right hi, mul_zero]
  rw [hsum]
  have hterm : ∀ i ∈ S,
      flipRatePoly L η i * ((-2 : RatePoly L) * spinProd S η) =
        -(sPoly L i * spinProd S η) + dPoly L i * spinProd (lowerSubset S i) η := by
    intro i hi
    calc
      flipRatePoly L η i * ((-2 : RatePoly L) * spinProd S η)
          = -(2 * flipRatePoly L η i) * spinProd S η := by ring
      _ = -(sPoly L i - dPoly L i * spinSign (leftSpin η i) * spinSign (η i)) *
            spinProd S η := by rw [two_mul_flipRatePoly]
      _ = -(sPoly L i * spinProd S η) +
            dPoly L i * (spinSign (leftSpin η i) * spinSign (η i) * spinProd S η) := by ring
      _ = -(sPoly L i * spinProd S η) + dPoly L i * spinProd (lowerSubset S i) η := by
            rw [spinSign_leftSpin_mul_spinProd hi]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, sSumPoly]
  ring

lemma generatorAction_spinProd (L : ℕ) (S : Finset (Fin L)) (η : Config L) :
    generatorActionR (flipRate L) (spinProd S) η =
      -(sSumFrac L S) * spinProd S η +
        ∑ i ∈ S, dFrac L i * spinProd (lowerSubset S i) η := by
  have hmap : ∀ (b : Bool),
      algebraMap (RatePoly L) (RateField L) (spinSign b) = spinSign b := by
    intro b; cases b <;> simp [spinSign]
  have hprod : ∀ (T : Finset (Fin L)) (τ : Config L),
      algebraMap (RatePoly L) (RateField L) (spinProd T τ) = spinProd T τ := by
    intro T τ
    simp [spinProd, map_prod, hmap]
  have h := congrArg (algebraMap (RatePoly L) (RateField L))
    (generatorActionPoly_spinProd L S η)
  simpa [generatorActionR, flipRate, sSumFrac, dFrac, map_sum, map_add, map_sub, map_mul,
    map_neg, hprod] using h

/-- Spin-moment stationarity recurrence Eq. (1). -/
def SpinRecurrence (L : ℕ) (W : Finset (Fin L) → RateField L) : Prop :=
  ∀ S : Finset (Fin L),
    sSumFrac L S * W S = ∑ i ∈ S, dFrac L i * W (lowerSubset S i)

/-- A vector `v` satisfies `M_L v = 0` iff its spin moments satisfy Eq. (1). -/
theorem mulVec_eq_zero_iff_spinRecurrence (L : ℕ) (v : Config L → RateField L) :
    (generatorMatrix L).mulVec v = 0 ↔ SpinRecurrence L (spinMoment v) := by
  constructor
  · intro hv S
    have h0 : ∑ η : Config L, spinProd S η * (generatorMatrix L).mulVec v η = 0 := by
      simp [hv]
    rw [generatorMatrix, sum_mul_generatorMatrixR_mulVec] at h0
    have h1 :
        (∑ η : Config L, generatorActionR (flipRate L) (spinProd S) η * v η) =
          -(sSumFrac L S) * spinMoment v S +
            ∑ i ∈ S, dFrac L i * spinMoment v (lowerSubset S i) := by
      calc
        (∑ η : Config L, generatorActionR (flipRate L) (spinProd S) η * v η)
            = ∑ η : Config L, (-(sSumFrac L S) * (spinProd S η * v η) +
                ∑ i ∈ S, dFrac L i * (spinProd (lowerSubset S i) η * v η)) := by
              refine Finset.sum_congr rfl ?_
              intro η _
              rw [generatorAction_spinProd, add_mul, Finset.sum_mul]
              congr 1
              · ring
              · refine Finset.sum_congr rfl ?_; intro i _; ring
        _ = -(sSumFrac L S) * spinMoment v S +
              ∑ i ∈ S, dFrac L i * spinMoment v (lowerSubset S i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [← Finset.mul_sum]; rfl
    rw [h1] at h0
    linear_combination -h0
  · intro hrec
    funext η
    have h2pow : ((2 : RateField L) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
    apply mul_left_cancel₀ h2pow
    simp only [Pi.zero_apply, mul_zero]
    rw [← hadamard_inversion ((generatorMatrix L).mulVec v) η]
    refine Finset.sum_eq_zero ?_
    intro S _
    have hmom : spinMoment ((generatorMatrix L).mulVec v) S = 0 := by
      unfold spinMoment
      rw [generatorMatrix, sum_mul_generatorMatrixR_mulVec]
      have h1 :
          (∑ τ : Config L, generatorActionR (flipRate L) (spinProd S) τ * v τ) =
            -(sSumFrac L S) * spinMoment v S +
              ∑ i ∈ S, dFrac L i * spinMoment v (lowerSubset S i) := by
        calc
          (∑ τ : Config L, generatorActionR (flipRate L) (spinProd S) τ * v τ)
              = ∑ τ : Config L, (-(sSumFrac L S) * (spinProd S τ * v τ) +
                  ∑ i ∈ S, dFrac L i * (spinProd (lowerSubset S i) τ * v τ)) := by
                refine Finset.sum_congr rfl ?_
                intro τ _
                rw [generatorAction_spinProd, add_mul, Finset.sum_mul]
                congr 1
                · ring
                · refine Finset.sum_congr rfl ?_; intro i _; ring
          _ = -(sSumFrac L S) * spinMoment v S +
                ∑ i ∈ S, dFrac L i * spinMoment v (lowerSubset S i) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
                congr 1
                refine Finset.sum_congr rfl ?_
                intro i _
                rw [← Finset.mul_sum]; rfl
      rw [h1, ← hrec S]
      ring
    rw [hmom, mul_zero]

/-- Uniqueness of solutions to the triangular spin-moment recurrence Eq. (1). -/
theorem spinRecurrence_unique (L : ℕ) {W₁ W₂ : Finset (Fin L) → RateField L}
    (h1 : SpinRecurrence L W₁) (h2 : SpinRecurrence L W₂) (h0 : W₁ ∅ = W₂ ∅) :
    W₁ = W₂ := by
  suffices h : ∀ n (S : Finset (Fin L)), subsetWeight S = n → W₁ S = W₂ S by
    funext S; exact h (subsetWeight S) S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS
    by_cases hempty : S = ∅
    · subst hempty; exact h0
    · have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
      apply mul_left_cancel₀ (sSumFrac_ne_zero L hne)
      rw [h1 S, h2 S]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [ih (subsetWeight (lowerSubset S i)) (hS ▸ subsetWeight_lowerSubset_lt hi)
        (lowerSubset S i) rfl]

/-- Canonical solution `W(S)` to Eq. (1) with `W(∅) = 1`, defined by well-founded recursion
on `subsetWeight S`. -/
def stationarySpinMoment (L : ℕ) (S : Finset (Fin L)) : RateField L :=
  if S = ∅ then 1
  else
    (sSumFrac L S)⁻¹ *
      S.attach.sum (fun i => dFrac L i.1 * stationarySpinMoment L (lowerSubset S i.1))
termination_by subsetWeight S
decreasing_by
  exact subsetWeight_lowerSubset_lt i.2

lemma stationarySpinMoment_empty (L : ℕ) : stationarySpinMoment L ∅ = 1 := by
  rw [stationarySpinMoment]
  simp

theorem stationarySpinMoment_recurrence (L : ℕ) :
    SpinRecurrence L (stationarySpinMoment L) := by
  intro S
  by_cases h : S = ∅
  · subst h
    simp [sSumFrac, sSumPoly]
  · have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp h
    conv_lhs => rw [stationarySpinMoment]
    rw [ite_eq_right h, ← mul_assoc, mul_inv_cancel₀ (sSumFrac_ne_zero L hne), one_mul]
    simpa using Finset.sum_attach S
      (fun i => dFrac L i * stationarySpinMoment L (lowerSubset S i))

/-- Unique rational stationary distribution `v_L` over `RateField L`, constructed via
the inverse Hadamard transform Eq. (2). -/
def stationaryDist (L : ℕ) (η : Config L) : RateField L :=
  ((2 : RateField L) ^ L)⁻¹ *
    ∑ S : Finset (Fin L), spinProd S η * stationarySpinMoment L S

theorem spinMoment_stationaryDist (L : ℕ) (S : Finset (Fin L)) :
    spinMoment (stationaryDist L) S = stationarySpinMoment L S := by
  unfold spinMoment stationaryDist
  have h2pow : ((2 : RateField L) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  calc
    (∑ η : Config L, spinProd S η * (((2 : RateField L) ^ L)⁻¹ *
        ∑ T : Finset (Fin L), spinProd T η * stationarySpinMoment L T))
        = ((2 : RateField L) ^ L)⁻¹ *
            ∑ η : Config L, spinProd S η *
              ∑ T : Finset (Fin L), spinProd T η * stationarySpinMoment L T := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro η _; ring
    _ = ((2 : RateField L) ^ L)⁻¹ * ((2 : RateField L) ^ L * stationarySpinMoment L S) := by
          rw [hadamard_forward]
    _ = stationarySpinMoment L S := by
          rw [← mul_assoc, inv_mul_cancel₀ h2pow, one_mul]

/-- The rational stationary distribution satisfies `M_L v_L = 0`. -/
theorem stationaryDist_mulVec (L : ℕ) :
    (generatorMatrix L).mulVec (stationaryDist L) = 0 := by
  rw [mulVec_eq_zero_iff_spinRecurrence]
  have h : spinMoment (stationaryDist L) = stationarySpinMoment L :=
    funext (spinMoment_stationaryDist L)
  rw [h]
  exact stationarySpinMoment_recurrence L

/-- The rational stationary distribution is normalized: `∑_η v_L(η) = 1`. -/
theorem stationaryDist_sum (L : ℕ) :
    ∑ η : Config L, stationaryDist L η = 1 := by
  rw [← spinMoment_empty, spinMoment_stationaryDist, stationarySpinMoment_empty]

/-- Uniqueness of the normalized rational stationary distribution over `RateField L`. -/
theorem stationaryDist_unique (L : ℕ) (v : Config L → RateField L)
    (hstat : (generatorMatrix L).mulVec v = 0)
    (hsum : ∑ η : Config L, v η = 1) :
    v = stationaryDist L := by
  have hW : spinMoment v = stationarySpinMoment L := by
    apply spinRecurrence_unique L ((mulVec_eq_zero_iff_spinRecurrence L v).mp hstat)
      (stationarySpinMoment_recurrence L)
    rw [spinMoment_empty, hsum, stationarySpinMoment_empty]
  funext η
  have h2pow : ((2 : RateField L) ^ L) ≠ 0 := pow_ne_zero L (by norm_num)
  apply mul_left_cancel₀ h2pow
  rw [← hadamard_inversion v η, hW]
  unfold stationaryDist
  rw [← mul_assoc, mul_inv_cancel₀ h2pow, one_mul]

/-- Complete algebraic existence and uniqueness of the stationary distribution `v_L`. -/
theorem stationaryDist_exists_unique (L : ℕ) :
    ∃! v : Config L → RateField L,
      (generatorMatrix L).mulVec v = 0 ∧ ∑ η : Config L, v η = 1 :=
  ⟨stationaryDist L, ⟨stationaryDist_mulVec L, stationaryDist_sum L⟩,
    fun v ⟨h1, h2⟩ => stationaryDist_unique L v h1 h2⟩

end

end AyyerGlauber
