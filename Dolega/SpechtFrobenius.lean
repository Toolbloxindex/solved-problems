module

public import Dolega.Partitions
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.RepresentationTheory.Character
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Symmetric Functions, Complex Specht Modules, Schur Basis, and Frobenius Characteristic

This module builds the genuine representation-theoretic and symmetric-function backbone for
Theorem 1 and Corollary 2 (`paper.tex`, Sections 1, 3, and 5):

1. `SymmFunc K := MvPolynomial ℕ+ K`: the ring of symmetric functions over `K` in the
   algebraically independent power-sum generators `p_k` (`k ≥ 1`), with homogeneous degree-`n`
   subspace `SymmFuncDeg K n` having basis `{pPart μ | μ : Nat.Partition n}`, permutation
   power-sum `pPerm σ = pPart (permPartition σ)`, and multiplicativity `pPerm_blockPerm` on
   disjoint block permutations.
2. Concrete complex **Specht modules** `SpechtModule ν = ℂ[S_n] · c_ν` for every `ν : PartOf n`,
   with unconditional proofs of irreducibility (`spechtRep_isIrreducible`) and pairwise
   non-isomorphism (`spechtRep_non_iso`).
3. **Schur basis & positivity**: defining `schur ν := frobRep (spechtRep ν) ∈ SymmFuncDeg ℂ n`,
   we prove via `Representation.char_orthonormal` and
   `Representation.card_inv_mul_sum_char_mul_char_eq_finrank` that `{schur ν | ν : PartOf n}`
   is a `ℂ`-basis of `SymmFuncDeg ℂ n` and that every finite-dimensional `S_n`-representation `ρ`
   satisfies `frobRep ρ = ∑ ν, (finrank ℂ (IntertwiningMap (spechtRep ν) ρ) : ℂ) • schur ν`.
4. **Exactness & parabolic induction**: additivity of `frobRep` on short exact sequences,
   Euler characteristic of bounded acyclic-below complexes, and multiplicativity
   `frobRep (Ind (⊠ V_B)) = ∏ B, frobRep V_B`.
-/

namespace Dolega

open scoped BigOperators Classical TensorProduct

/-! ### 1. Ring of Symmetric Functions `SymmFunc K = K[p_1, p_2, ...]` -/

/-- The ring of symmetric functions over `K`, realized as the polynomial ring `K[p_1, p_2, ...]`
in the algebraically independent power-sum symmetric functions `p_k` (`k ≥ 1`). -/
abbrev SymmFunc (K : Type*) [CommSemiring K] := MvPolynomial ℕ+ K

/-- The `k`-th power-sum symmetric function `p_k` (`k : ℕ+`). -/
noncomputable def pGen {K : Type*} [CommSemiring K] (k : ℕ+) : SymmFunc K :=
  MvPolynomial.X k

/-- The exponent vector `ℕ+ →₀ ℕ` corresponding to a partition `μ : Nat.Partition n`. -/
noncomputable def partToFinsupp {n : ℕ} (μ : Nat.Partition n) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset (μ.parts.toFinset.attach.image fun x =>
      ⟨x.1, μ.parts_pos (Multiset.mem_toFinset.mp x.2)⟩)
    (fun k => μ.parts.count (k : ℕ))
    (fun k hk =>
      Finset.mem_image.mpr
        ⟨⟨(k : ℕ), Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hk))⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩)

lemma partToFinsupp_apply {n : ℕ} (μ : Nat.Partition n) (k : ℕ+) :
    partToFinsupp μ k = μ.parts.count (k : ℕ) := rfl

lemma partToFinsupp_injective (n : ℕ) : Function.Injective (partToFinsupp (n := n)) := by
  intro μ₁ μ₂ h
  apply Nat.Partition.ext
  ext k
  by_cases hk : 0 < k
  · exact congrFun (congrArg DFunLike.coe h) ⟨k, hk⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    have h1 : (0 : ℕ) ∉ μ₁.parts := fun hm => Nat.lt_irrefl 0 (μ₁.parts_pos hm)
    have h2 : (0 : ℕ) ∉ μ₂.parts := fun hm => Nat.lt_irrefl 0 (μ₂.parts_pos hm)
    rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]

/-- The power-sum monomial `p_μ = ∏_{k ∈ μ} p_k` in `SymmFunc K`. -/
noncomputable def pPart {K : Type*} [CommSemiring K] {n : ℕ} (μ : Nat.Partition n) : SymmFunc K :=
  MvPolynomial.monomial (partToFinsupp μ) 1

lemma pPart_mul_of_add {K : Type*} [CommSemiring K] {n₁ n₂ : ℕ}
    (μ₁ : Nat.Partition n₁) (μ₂ : Nat.Partition n₂) (μ : Nat.Partition (n₁ + n₂))
    (hparts : μ.parts = μ₁.parts + μ₂.parts) :
    pPart (K := K) μ = pPart (K := K) μ₁ * pPart (K := K) μ₂ := by
  unfold pPart
  rw [MvPolynomial.monomial_mul_monomial, mul_one]
  have hfs : partToFinsupp μ = partToFinsupp μ₁ + partToFinsupp μ₂ := by
    ext k
    simp [partToFinsupp_apply, hparts]
  rw [hfs]

lemma pPart_zero {K : Type*} [CommSemiring K] (μ : Nat.Partition 0) :
    pPart (K := K) μ = 1 := by
  have h0 : μ.parts = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have hpos : 0 < a := μ.parts_pos ha
    have hle : a ≤ μ.parts.sum := Multiset.le_sum_of_mem ha
    rw [μ.parts_sum] at hle
    omega
  unfold pPart
  have hfs : partToFinsupp μ = 0 := by
    ext k
    rw [partToFinsupp_apply, h0]
    simp
  rw [hfs, MvPolynomial.monomial_zero', map_one]

/-- Full cycle partition of `σ ∈ S_n` as a `Nat.Partition n`. -/
noncomputable def permPartition {n : ℕ} (σ : Equiv.Perm (Fin n)) : Nat.Partition n where
  parts := (Equiv.Perm.partition σ).parts
  parts_pos := (Equiv.Perm.partition σ).parts_pos
  parts_sum := (Equiv.Perm.partition σ).parts_sum.trans (Fintype.card_fin n)

/-- Power-sum monomial `p_{ρ(σ)}` of a permutation `σ ∈ S_n`. -/
noncomputable def pPerm {K : Type*} [CommSemiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SymmFunc K :=
  pPart (permPartition σ)

lemma permPartition_conj {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
    permPartition (g * σ * g⁻¹) = permPartition σ := by
  apply Nat.Partition.ext
  have h : IsConj σ (g * σ * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
  have heq : (g * σ * g⁻¹).partition = σ.partition := (Equiv.Perm.partition_eq_of_isConj.mp h).symm
  change (g * σ * g⁻¹).partition.parts = σ.partition.parts
  rw [heq]

lemma pPerm_conj {K : Type*} [CommSemiring K] {n : ℕ} (g σ : Equiv.Perm (Fin n)) :
    pPerm (K := K) (g * σ * g⁻¹) = pPerm σ := by
  simp [pPerm, permPartition_conj]

lemma permPartition_eq_iff_isConj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permPartition σ = permPartition τ ↔ IsConj σ τ := by
  rw [Equiv.Perm.partition_eq_of_isConj]
  constructor
  · intro h
    apply Nat.Partition.ext
    exact congrArg (fun p : Nat.Partition n => p.parts) h
  · intro h
    apply Nat.Partition.ext
    exact congrArg (fun p : Nat.Partition (Fintype.card (Fin n)) => p.parts) h

/-- Every `μ : Nat.Partition n` is the cycle partition of some permutation `σ ∈ S_n`. -/
lemma permPartition_surjective (n : ℕ) : Function.Surjective (permPartition (n := n)) := by
  intro μ
  let m : Multiset ℕ := μ.parts.filter (2 ≤ ·)
  have hm_le : m.sum ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin, ← μ.parts_sum]
    have hle : m ≤ μ.parts := Multiset.filter_le _ _
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
    rw [ht, Multiset.sum_add]
    exact Nat.le_add_right _ _
  have hm_ge2 : ∀ a ∈ m, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (α := Fin n)).mpr ⟨hm_le, hm_ge2⟩
  refine ⟨σ, Nat.Partition.ext ?_⟩
  change σ.cycleType + Multiset.replicate (Fintype.card (Fin n) - σ.support.card) 1 = μ.parts
  rw [Fintype.card_fin, ← Equiv.Perm.sum_cycleType, hσ]
  have hsplit : μ.parts = m + μ.parts.filter (fun k => ¬ 2 ≤ k) :=
    (Multiset.filter_add_not (2 ≤ ·) μ.parts).symm
  have hones : μ.parts.filter (fun k => ¬ 2 ≤ k) =
      Multiset.replicate (μ.parts.filter (fun k => ¬ 2 ≤ k)).card 1 := by
    refine Multiset.eq_replicate.mpr ⟨rfl, fun a ha => ?_⟩
    obtain ⟨hm1, hm2⟩ := Multiset.mem_filter.mp ha
    have hpos := μ.parts_pos hm1
    omega
  have hcard : (μ.parts.filter (fun k => ¬ 2 ≤ k)).card = n - m.sum := by
    have hsum := congrArg Multiset.sum hsplit
    rw [μ.parts_sum, Multiset.sum_add, hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    omega
  conv_rhs => rw [hsplit, hones, hcard]

/-- Homogeneous degree-`n` subspace `Λ_n` of `SymmFunc K`, spanned by `{p_μ : μ ⊢ n}`. -/
noncomputable def SymmFuncDeg (K : Type*) [CommSemiring K] (n : ℕ) :
    Submodule K (SymmFunc K) :=
  Submodule.span K (Set.range (pPart (K := K) (n := n)))

lemma pPart_mem_symmFuncDeg {K : Type*} [CommSemiring K] {n : ℕ} (μ : Nat.Partition n) :
    pPart (K := K) μ ∈ SymmFuncDeg K n :=
  Submodule.subset_span ⟨μ, rfl⟩

lemma pPerm_mem_symmFuncDeg {K : Type*} [CommSemiring K] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    pPerm (K := K) σ ∈ SymmFuncDeg K n :=
  pPart_mem_symmFuncDeg (permPartition σ)

lemma pPart_linearIndependent (K : Type*) [Field K] (n : ℕ) :
    LinearIndependent K (pPart (K := K) (n := n)) := by
  rw [linearIndependent_iff']
  intro s g hsum μ hμ
  have hcoeff := congrArg (·.coeff (partToFinsupp μ)) hsum
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, pPart, MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single μ] at hcoeff
  · simpa using hcoeff
  · intro τ _ hne
    have hneq : partToFinsupp τ ≠ partToFinsupp μ := fun h => hne (partToFinsupp_injective n h)
    simp [hneq]
  · intro h; exact absurd hμ h

/-- Explicit power-sum basis `{p_μ : μ ⊢ n}` of `SymmFuncDeg K n`. -/
noncomputable def pPartBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (Nat.Partition n) K (SymmFuncDeg K n) :=
  Module.Basis.mk
    (v := fun μ => ⟨pPart μ, pPart_mem_symmFuncDeg μ⟩)
    (by
      have hi := pPart_linearIndependent K n
      refine LinearIndependent.of_comp (SymmFuncDeg K n).subtype hi)
    (by
      intro ⟨x, hx⟩ _
      unfold SymmFuncDeg at hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, hc⟩ := hx
      rw [Submodule.mem_span_range_iff_exists_fun]
      exact ⟨c, Subtype.ext (by simpa [Submodule.coe_sum] using hc)⟩)

lemma finrank_symmFuncDeg (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (SymmFuncDeg K n) = Fintype.card (Nat.Partition n) := by
  rw [Module.finrank_eq_card_basis (pPartBasis K n)]

/-! ### 1.1 Multiplicativity of `pPerm` on Disjoint Block Permutations -/

/-- Given a family of disjoint blocks `(L_a)_{a ∈ s}` partitioning `Fin n` with `e_a : Fin (m a) ≃ L_a`,
embed a tuple of permutations `h : ∀ a ∈ s, Perm (Fin (m a))` into `Perm (Fin n)`. -/
noncomputable def blockPermEmbed {ι : Type*} [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (L : ι → Finset (Fin n))
    (hdisj : (s : Set ι).PairwiseDisjoint L)
    (_hcover : s.biUnion L = Finset.univ)
    (m : ι → ℕ) (e : ∀ a ∈ s, Fin (m a) ≃ L a)
    (h : ∀ a ∈ s, Equiv.Perm (Fin (m a))) : Equiv.Perm (Fin n) :=
  s.attach.noncommProd
    (fun a => (h a.1 a.2).extendDomain (e a.1 a.2))
    (by
      intro a _ b _ hab
      have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hd : Equiv.Perm.Disjoint ((h a.1 a.2).extendDomain (e a.1 a.2))
          ((h b.1 b.2).extendDomain (e b.1 b.2)) := by
        intro x
        by_cases hxa : x ∈ L a.1
        · right
          have hxb : x ∉ L b.1 := Finset.disjoint_left.mp (hdisj a.2 b.2 hne) hxa
          exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxb
        · left
          exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxa
      exact hd.commute)

lemma pPerm_blockPermEmbed {K : Type*} [CommRing K] {ι : Type*} [DecidableEq ι] {n : ℕ}
    (s : Finset ι) (L : ι → Finset (Fin n))
    (hdisj : (s : Set ι).PairwiseDisjoint L)
    (hcover : s.biUnion L = Finset.univ)
    (m : ι → ℕ) (e : ∀ a ∈ s, Fin (m a) ≃ L a)
    (h : ∀ a ∈ s, Equiv.Perm (Fin (m a))) :
    pPerm (K := K) (blockPermEmbed s L hdisj hcover m e h) =
      ∏ a ∈ s.attach, pPerm (K := K) (h a.1 a.2) := by
  let g : {a : ι // a ∈ s} → Equiv.Perm (Fin n) := fun a => (h a.1 a.2).extendDomain (e a.1 a.2)
  have hpair : (s.attach : Set {a : ι // a ∈ s}).Pairwise fun a b => Equiv.Perm.Disjoint (g a) (g b) := by
    intro a _ b _ hab x
    have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    by_cases hxa : x ∈ L a.1
    · right
      exact Equiv.Perm.extendDomain_apply_not_subtype _ _
        (Finset.disjoint_left.mp (hdisj a.2 b.2 hne) hxa)
    · left
      exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxa
  have hcomm : (s.attach : Set {a : ι // a ∈ s}).Pairwise fun a b => Commute (g a) (g b) :=
    fun a ha b hb hab => (hpair ha hb hab).commute
  have hct : (blockPermEmbed s L hdisj hcover m e h).cycleType =
      ∑ a ∈ s.attach, (h a.1 a.2).cycleType := by
    change (s.attach.noncommProd g hcomm).cycleType = _
    rw [Equiv.Perm.Disjoint.cycleType_noncommProd hpair]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Equiv.Perm.cycleType_extendDomain (e a.1 a.2)
  have hcard_sum : ∑ a ∈ s.attach, m a.1 = n := by
    have h1 : ∀ a : {a : ι // a ∈ s}, m a.1 = (L a.1).card := fun a => by
      have := Fintype.card_congr (e a.1 a.2)
      simpa using this
    simp_rw [h1]
    rw [Finset.sum_attach s (fun a => (L a).card), ← Finset.card_biUnion hdisj, hcover,
      Finset.card_univ, Fintype.card_fin]
  have hsupp_sum : (blockPermEmbed s L hdisj hcover m e h).support.card =
      ∑ a ∈ s.attach, (h a.1 a.2).support.card := by
    rw [← Equiv.Perm.sum_cycleType, hct, Multiset.sum_sum]
    refine Finset.sum_congr rfl fun a _ => Equiv.Perm.sum_cycleType _
  have hparts : (permPartition (blockPermEmbed s L hdisj hcover m e h)).parts =
      ∑ a ∈ s.attach, (permPartition (h a.1 a.2)).parts := by
    change (blockPermEmbed s L hdisj hcover m e h).cycleType +
        Multiset.replicate (Fintype.card (Fin n) - (blockPermEmbed s L hdisj hcover m e h).support.card) 1 =
      ∑ a ∈ s.attach, ((h a.1 a.2).cycleType +
        Multiset.replicate (Fintype.card (Fin (m a.1)) - (h a.1 a.2).support.card) 1)
    rw [Finset.sum_add_distrib, hct, Fintype.card_fin, hsupp_sum]
    congr 1
    have hrep : ∀ (t : Finset {a : ι // a ∈ s}) (f : {a : ι // a ∈ s} → ℕ),
        ∑ a ∈ t, Multiset.replicate (f a) 1 = Multiset.replicate (∑ a ∈ t, f a) 1 := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Multiset.replicate_add]
    rw [hrep s.attach (fun a => Fintype.card (Fin (m a.1)) - (h a.1 a.2).support.card)]
    congr 1
    have hle : ∀ a ∈ s.attach, (h a.1 a.2).support.card ≤ m a.1 := fun a _ => by
      simpa using (h a.1 a.2).support.card_le_univ
    have hsub : ∑ a ∈ s.attach, (m a.1 - (h a.1 a.2).support.card) +
        ∑ a ∈ s.attach, (h a.1 a.2).support.card = ∑ a ∈ s.attach, m a.1 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hle a ha)
    simp only [Fintype.card_fin]
    omega
  unfold pPerm pPart
  have hmon_prod : ∏ a ∈ s.attach, (MvPolynomial.monomial (partToFinsupp (permPartition (h a.1 a.2))) (1 : K)) =
      MvPolynomial.monomial (∑ a ∈ s.attach, partToFinsupp (permPartition (h a.1 a.2))) 1 := by
    clear hparts hct hsupp_sum hcard_sum hcomm hpair
    induction s.attach using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmon_prod]
  apply congrArg (fun e => MvPolynomial.monomial e (1 : K))
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [partToFinsupp_apply, hparts]
  clear hparts hct hsupp_sum hcard_sum hcomm hpair hmon_prod
  induction s.attach using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

/-! ### 2. Concrete Complex Specht Modules `SpechtModule ν` & Irreducibility -/

/-- Cells of a partition `ν : PartOf n`. -/
abbrev Cells {n : ℕ} (ν : PartOf n) := {c : ℕ × ℕ // c ∈ ν.1.diag.cells}

/-- Canonical bijection between the cells of `ν : PartOf n` and `Fin n`. -/
noncomputable def cellEquiv {n : ℕ} (ν : PartOf n) : Cells ν ≃ Fin n :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe ν.1.diag.cells).trans ν.2)

/-- Row stabilizer `R_ν ≤ Perm (Cells ν)`. -/
def rowStab {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Cells ν)) where
  carrier := {p | ∀ c : Cells ν, (p c).1.1 = c.1.1}
  mul_mem' {_p₁ p₂} h₁ h₂ c := (h₁ (p₂ c)).trans (h₂ c)
  one_mem' _ := rfl
  inv_mem' {p} h c := ((congrArg (fun x : Cells ν => x.1.1) (p.apply_symm_apply c)).symm.trans (h (p⁻¹ c))).symm

/-- Column stabilizer `C_ν ≤ Perm (Cells ν)`. -/
def colStab {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Cells ν)) where
  carrier := {q | ∀ c : Cells ν, (q c).1.2 = c.1.2}
  mul_mem' {_q₁ q₂} h₁ h₂ c := (h₁ (q₂ c)).trans (h₂ c)
  one_mem' _ := rfl
  inv_mem' {q} h c := ((congrArg (fun x : Cells ν => x.1.2) (q.apply_symm_apply c)).symm.trans (h (q⁻¹ c))).symm

lemma rowStab_inf_colStab {n : ℕ} (ν : PartOf n) : rowStab ν ⊓ colStab ν = ⊥ := by
  ext p
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨hr, hc⟩; apply Equiv.ext; intro c; exact Subtype.ext (Prod.ext (hr c) (hc c))
  · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- Group algebra `ℂ[S_n]`. -/
abbrev AlgSn (n : ℕ) := MonoidAlgebra ℂ (Equiv.Perm (Fin n))

/-- Transport `Perm (Cells ν) ≃* Perm (Fin n)`. -/
noncomputable def permCellEquiv {n : ℕ} (ν : PartOf n) :
    Equiv.Perm (Cells ν) ≃* Equiv.Perm (Fin n) where
  toEquiv := (cellEquiv ν).permCongr
  map_mul' a b := Equiv.ext fun i =>
    congrArg (cellEquiv ν) (congrArg a ((cellEquiv ν).symm_apply_apply (b ((cellEquiv ν).symm i))).symm)

/-- Row stabilizer in `S_n`. -/
noncomputable def rowStabFin {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Fin n)) :=
  (rowStab ν).map (permCellEquiv ν).toMonoidHom

/-- Column stabilizer in `S_n`. -/
noncomputable def colStabFin {n : ℕ} (ν : PartOf n) : Subgroup (Equiv.Perm (Fin n)) :=
  (colStab ν).map (permCellEquiv ν).toMonoidHom

lemma rowStabFin_inf_colStabFin {n : ℕ} (ν : PartOf n) :
    rowStabFin ν ⊓ colStabFin ν = ⊥ := by
  ext g
  simp only [Subgroup.mem_inf, Subgroup.mem_bot, rowStabFin, colStabFin, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
    have heq : q = p := (permCellEquiv ν).injective hqp
    subst heq
    have hbot : q ∈ rowStab ν ⊓ colStab ν := ⟨hp, hq⟩
    rw [rowStab_inf_colStab, Subgroup.mem_bot] at hbot
    rw [hbot, map_one]
  · rintro rfl
    exact ⟨⟨1, (rowStab ν).one_mem, map_one _⟩, ⟨1, (colStab ν).one_mem, map_one _⟩⟩

/-- Row symmetrizer `a_ν = ∑_{p ∈ R_ν} p` in `ℂ[S_n]`. -/
noncomputable def aElem {n : ℕ} (ν : PartOf n) : AlgSn n :=
  ∑ p : rowStabFin ν, MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) p.1

/-- Column antisymmetrizer `b_ν = ∑_{q ∈ C_ν} sgn(q) q` in `ℂ[S_n]`. -/
noncomputable def bElem {n : ℕ} (ν : PartOf n) : AlgSn n :=
  ∑ q : colStabFin ν, ((Equiv.Perm.sign q.1 : ℤ) : ℂ) •
    MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) q.1

/-- Young symmetrizer `c_ν = b_ν · a_ν` in `ℂ[S_n]`. -/
noncomputable def cElem {n : ℕ} (ν : PartOf n) : AlgSn n :=
  bElem ν * aElem ν

lemma algSn_eq_sum {n : ℕ} (x : AlgSn n) :
    x = ∑ g : Equiv.Perm (Fin n), x.coeff g • MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single h]
  · simp [MonoidAlgebra.of_apply]
  · intro g _ hne; simp [MonoidAlgebra.of_apply, hne]
  · intro hh; exact absurd (Finset.mem_univ h) hh

lemma aElem_mul_row_left {n : ℕ} (ν : PartOf n) {p : Equiv.Perm (Fin n)} (hp : p ∈ rowStabFin ν) :
    MonoidAlgebra.of ℂ _ p * aElem ν = aElem ν := by
  unfold aElem
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨p, hp⟩ : rowStabFin ν)) _ _ fun x => ?_
  rw [← map_mul]; rfl

lemma aElem_mul_row_right {n : ℕ} (ν : PartOf n) {p : Equiv.Perm (Fin n)} (hp : p ∈ rowStabFin ν) :
    aElem ν * MonoidAlgebra.of ℂ _ p = aElem ν := by
  unfold aElem
  rw [Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨p, hp⟩ : rowStabFin ν)) _ _ fun x => ?_
  rw [← map_mul]; rfl

lemma bElem_mul_col_left {n : ℕ} (ν : PartOf n) {q : Equiv.Perm (Fin n)} (hq : q ∈ colStabFin ν) :
    MonoidAlgebra.of ℂ _ q * bElem ν = ((Equiv.Perm.sign q : ℤ) : ℂ) • bElem ν := by
  unfold bElem
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨q, hq⟩ : colStabFin ν)) _ _ fun x => ?_
  rw [mul_smul_comm, ← map_mul, smul_smul]
  congr 1
  have hsq : ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
  change ((Equiv.Perm.sign x.1 : ℤ) : ℂ) =
    ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign (q * x.1) : ℤ) : ℂ)
  rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, hsq, one_mul]

lemma bElem_mul_col_right {n : ℕ} (ν : PartOf n) {q : Equiv.Perm (Fin n)} (hq : q ∈ colStabFin ν) :
    bElem ν * MonoidAlgebra.of ℂ _ q = ((Equiv.Perm.sign q : ℤ) : ℂ) • bElem ν := by
  unfold bElem
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨q, hq⟩ : colStabFin ν)) _ _ fun x => ?_
  rw [smul_mul_assoc, ← map_mul, smul_smul]
  congr 1
  have hsq : ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign q : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]
  change ((Equiv.Perm.sign x.1 : ℤ) : ℂ) =
    ((Equiv.Perm.sign q : ℤ) : ℂ) * ((Equiv.Perm.sign (x.1 * q) : ℤ) : ℂ)
  rw [map_mul, Units.val_mul, Int.cast_mul, mul_comm ((Equiv.Perm.sign x.1 : ℤ) : ℂ),
    ← mul_assoc, hsq, one_mul]

lemma cElem_coeff_one {n : ℕ} (ν : PartOf n) : (cElem ν).coeff 1 = 1 := by
  unfold cElem bElem aElem
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, ← map_mul]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have hterm : ∀ q : colStabFin ν,
      (∑ p : rowStabFin ν,
        (((Equiv.Perm.sign q.1 : ℤ) : ℂ) • MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) (q.1 * p.1))).coeff 1 =
        if q.1 = 1 then 1 else 0 := by
    intro q
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hq1 : q.1 = 1
    · rw [ite_eq_left hq1, Finset.sum_eq_single (1 : rowStabFin ν)]
      · simp [hq1, MonoidAlgebra.of_apply]
      · intro p _ hp
        have hne : q.1 * p.1 ≠ 1 := by
          rw [hq1, one_mul]; exact fun h => hp (Subtype.ext h)
        simp [MonoidAlgebra.of_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hq1]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : q.1 * p.1 ≠ 1 := by
        intro heq
        have hqp : q.1 = p.1⁻¹ := eq_inv_of_mul_eq_one_left heq
        have hmem : q.1 ∈ rowStabFin ν ⊓ colStabFin ν := ⟨hqp ▸ (rowStabFin ν).inv_mem p.2, q.2⟩
        rw [rowStabFin_inf_colStabFin, Subgroup.mem_bot] at hmem
        exact hq1 hmem
      simp [MonoidAlgebra.of_apply, hne]
  rw [Finset.sum_congr rfl fun q _ => hterm q]
  rw [Finset.sum_eq_single (1 : colStabFin ν)]
  · simp
  · intro q _ hq
    have hq' : q.1 ≠ 1 := fun h => hq (Subtype.ext h)
    simp [hq']
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cElem_ne_zero {n : ℕ} (ν : PartOf n) : cElem ν ≠ 0 := by
  intro h
  have := congrArg (fun x : AlgSn n => x.coeff 1) h
  rw [cElem_coeff_one] at this
  exact one_ne_zero this

/-- The complex Specht module `S^ν = ℂ[S_n] · c_ν` as a subspace of `ℂ[S_n]`. -/
noncomputable def SpechtModule {n : ℕ} (ν : PartOf n) : Submodule ℂ (AlgSn n) :=
  LinearMap.range (LinearMap.mulRight ℂ (cElem ν))

lemma spechtRep_mul_mem {n : ℕ} (ν : PartOf n) (g : Equiv.Perm (Fin n)) (v : SpechtModule ν) :
    MonoidAlgebra.of ℂ _ g * v.1 ∈ SpechtModule ν := by
  rcases v.2 with ⟨x, hx⟩
  exact ⟨MonoidAlgebra.of ℂ _ g * x, by
    change (MonoidAlgebra.of ℂ _ g * x) * cElem ν = MonoidAlgebra.of ℂ _ g * v.1
    rw [mul_assoc]; exact congrArg (MonoidAlgebra.of ℂ _ g * ·) hx⟩

lemma spechtRep_map_one {n : ℕ} (ν : PartOf n) :
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ (1 : Equiv.Perm (Fin n)) * v.1, spechtRep_mul_mem ν 1 v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) = 1 := by
  ext v : 1
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, one_mul]
  rfl

lemma spechtRep_map_mul {n : ℕ} (ν : PartOf n) (g₁ g₂ : Equiv.Perm (Fin n)) :
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ (g₁ * g₂) * v.1, spechtRep_mul_mem ν (g₁ * g₂) v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) =
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ g₁ * v.1, spechtRep_mul_mem ν g₁ v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) *
    ({ toFun := fun v : SpechtModule ν => ⟨MonoidAlgebra.of ℂ _ g₂ * v.1, spechtRep_mul_mem ν g₂ v⟩
       map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
       map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) } : Module.End ℂ (SpechtModule ν)) := by
  ext v : 1
  apply Subtype.ext
  change MonoidAlgebra.of ℂ _ (g₁ * g₂) * v.1 =
    MonoidAlgebra.of ℂ _ g₁ * (MonoidAlgebra.of ℂ _ g₂ * v.1)
  rw [map_mul, mul_assoc]

/-- Left `S_n`-representation on `SpechtModule ν`. -/
noncomputable def spechtRep {n : ℕ} (ν : PartOf n) :
    Representation ℂ (Equiv.Perm (Fin n)) (SpechtModule ν) where
  toFun g :=
    { toFun := fun v => ⟨MonoidAlgebra.of ℂ _ g * v.1, spechtRep_mul_mem ν g v⟩
      map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (mul_smul_comm c _ _) }
  map_one' := spechtRep_map_one ν
  map_mul' := spechtRep_map_mul ν

/-- Adjoint involution `x* = ∑_g conj(x_g) g⁻¹` on `ℂ[S_n]`. -/
noncomputable def algStar {n : ℕ} (x : AlgSn n) : AlgSn n :=
  ∑ g : Equiv.Perm (Fin n), star (x.coeff g) • MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g⁻¹

lemma algStar_mul_coeff_one {n : ℕ} (x : AlgSn n) :
    (algStar x * x).coeff 1 = ∑ g : Equiv.Perm (Fin n), star (x.coeff g) * x.coeff g := by
  conv_lhs => rw [algSn_eq_sum x]
  unfold algStar
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single g]
  · simp [MonoidAlgebra.of_apply]
  · intro h _ hne
    have hmul : g⁻¹ * h ≠ 1 := fun heq => hne ((inv_mul_eq_one.mp heq).symm)
    simp [MonoidAlgebra.of_apply, hmul]
  · intro hg; exact absurd (Finset.mem_univ g) hg

lemma algStar_mul_coeff_one_ne_zero {n : ℕ} {x : AlgSn n} (hx : x ≠ 0) :
    (algStar x * x).coeff 1 ≠ 0 := by
  rw [algStar_mul_coeff_one]
  intro h0
  have hre : (∑ g : Equiv.Perm (Fin n), star (x.coeff g) * x.coeff g).re = 0 := by rw [h0]; simp
  rw [Complex.re_sum] at hre
  have hnonneg : ∀ g ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      0 ≤ (star (x.coeff g) * x.coeff g).re := fun g _ => by
    change 0 ≤ (starRingEnd ℂ (x.coeff g) * x.coeff g).re
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    nlinarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
  apply hx
  apply MonoidAlgebra.coeff_injective
  ext g
  have hg := hall g (Finset.mem_univ g)
  change (starRingEnd ℂ (x.coeff g) * x.coeff g).re = 0 at hg
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hg
  have hr : (x.coeff g).re = 0 := by nlinarith
  have hi : (x.coeff g).im = 0 := by nlinarith
  exact Complex.ext hr hi

lemma trace_mulRight_algSn {n : ℕ} (y : AlgSn n) :
    LinearMap.trace ℂ (AlgSn n) (LinearMap.mulRight ℂ y) = (n.factorial : ℂ) * y.coeff 1 := by
  let b : Module.Basis (Equiv.Perm (Fin n)) ℂ (AlgSn n) :=
    MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ g : Equiv.Perm (Fin n),
      (LinearMap.toMatrix b b (LinearMap.mulRight ℂ y)) g g = y.coeff 1 := by
    intro g
    rw [LinearMap.toMatrix_apply]
    change (b.repr (b g * y)) g = y.coeff 1
    have hbg : b g = MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) g := by
      apply MonoidAlgebra.coeff_injective; ext h
      simp [b, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    have hrepr : ∀ z : AlgSn n, b.repr z g = z.coeff g := fun z => rfl
    rw [hbg, hrepr]
    conv_lhs => rw [algSn_eq_sum y]
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, ← map_mul]
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp [MonoidAlgebra.of_apply]
    · intro h _ hne
      have hgh : g * h ≠ g := fun heq => hne (mul_left_cancel (heq.trans (mul_one g).symm))
      simp [MonoidAlgebra.of_apply, hgh]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [Matrix.diag_apply, hdiag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Trace of a square-zero endomorphism is zero (`T^2 = 0 → tr(T) = 0`). -/
lemma trace_eq_zero_of_sq_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {T : Module.End ℂ V} (hT : T * T = 0) :
    LinearMap.trace ℂ V T = 0 := by
  let K : Submodule ℂ V := LinearMap.ker T
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let bK := Module.Basis.ofVectorSpace ℂ K
  let bW := Module.Basis.ofVectorSpace ℂ W
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ K) :=
    Module.Finite.finite_basis bK
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ W) :=
    Module.Finite.finite_basis bW
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ K)
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ W)
  let e : (K × W) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl K W hKW
  let b : Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ K ⊕ Module.Basis.ofVectorSpaceIndex ℂ W)
      ℂ V := (bK.prod bW).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rcases i with ik | iw
  · have hmem : b (Sum.inl ik) ∈ K := by
      have he : b (Sum.inl ik) = (bK ik).1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, e]
        change (bK ik).1 + (0 : W).1 = (bK ik).1
        simp
      rw [he]; exact (bK ik).2
    have h0 : T (b (Sum.inl ik)) = 0 := hmem
    rw [h0, map_zero, Finsupp.zero_apply]
  · have hmem : T (b (Sum.inr iw)) ∈ K := by
      change T (T (b (Sum.inr iw))) = 0
      have := congrArg (fun f : Module.End ℂ V => f (b (Sum.inr iw))) hT
      simpa using this
    have hrep : e.symm (T (b (Sum.inr iw))) = (⟨T (b (Sum.inr iw)), hmem⟩, 0) := by
      apply e.injective
      rw [e.apply_symm_apply]
      change T (b (Sum.inr iw)) = T (b (Sum.inr iw)) + 0
      rw [add_zero]
    have h1 : (b.repr (T (b (Sum.inr iw)))) (Sum.inr iw) =
        (bW.repr (e.symm (T (b (Sum.inr iw)))).2) iw := by
      simp [b]
    simp [h1, hrep]

/-! #### Von Neumann / Young Lemma (Diagonal & Off-Diagonal) -/

/-- Diagonal Von Neumann lemma (`ν = μ`): either `g = q * p` with `q ∈ C_ν, p ∈ R_ν`,
or two distinct cells in the same row of `ν` are sent by `g` to the same column of `ν`. -/
lemma perm_cells_decomp_or_swap {n : ℕ} (ν : PartOf n) (g : Equiv.Perm (Cells ν)) :
    (∃ q ∈ colStab ν, ∃ p ∈ rowStab ν, g = q * p) ∨
      (∃ c₁ c₂ : Cells ν, c₁ ≠ c₂ ∧ c₁.1.1 = c₂.1.1 ∧ (g c₁).1.2 = (g c₂).1.2) := by
  by_cases hcol : ∃ c₁ c₂ : Cells ν, c₁ ≠ c₂ ∧ c₁.1.1 = c₂.1.1 ∧ (g c₁).1.2 = (g c₂).1.2
  · exact Or.inr hcol
  · left
    push Not at hcol
    have hcol_lt : ∀ i : ℕ, ∀ c : Cells ν, c.1.1 = i → (g c).1.2 < ν.1.part i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro c hc
        by_contra hge
        push Not at hge
        let j := (g c).1.2
        have hcolLen_le : ν.1.diag.colLen j ≤ i := by
          by_contra hgt
          have hmem : (i, j) ∈ ν.1.diag := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
          have hlt : j < ν.1.part i := ν.1.mem_diag_iff.mp hmem
          omega
        have hhit : ∀ r : ℕ, r < ν.1.diag.colLen j → ∃ d : Cells ν, d.1.1 = r ∧ (g d).1.2 = j := by
          intro r hr
          have hr_lt : r < i := lt_of_lt_of_le hr hcolLen_le
          have hj_lt : j < ν.1.part r :=
            ν.1.mem_diag_iff.mp (YoungDiagram.mem_iff_lt_colLen.mpr hr)
          let rowR : Finset (Cells ν) := Finset.univ.filter (fun d : Cells ν => d.1.1 = r)
          have hcardR : rowR.card = ν.1.part r := by
            change rowR.card = ν.1.diag.rowLen r
            rw [ν.1.diag.rowLen_eq_card]
            refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
            · intro d hd
              simp only [rowR, Finset.mem_filter, Finset.mem_univ, true_and] at hd
              exact YoungDiagram.mem_row_iff.mpr ⟨d.2, hd⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro d hd
              rw [YoungDiagram.mem_row_iff] at hd
              exact ⟨⟨d, hd.1⟩, by simp [rowR, hd.2], rfl⟩
          let img : Finset ℕ := rowR.image (fun d => (g d).1.2)
          have himg_sub : img ⊆ Finset.range (ν.1.part r) := by
            intro x hx
            simp only [img, Finset.mem_image, rowR, Finset.mem_filter, Finset.mem_univ,
              true_and] at hx
            rcases hx with ⟨d, hdr, rfl⟩
            exact Finset.mem_range.mpr (ih r hr_lt d hdr)
          have himg_card : img.card = rowR.card := by
            refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
            simp only [Finset.mem_coe, rowR, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            by_contra hne
            exact hcol a b hne (ha.trans hb.symm) hab
          have himg_eq : img = Finset.range (ν.1.part r) :=
            Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_range, himg_card, hcardR])
          have hj_mem : j ∈ img := by rw [himg_eq, Finset.mem_range]; exact hj_lt
          simp only [img, Finset.mem_image, rowR, Finset.mem_filter, Finset.mem_univ,
            true_and] at hj_mem
          exact hj_mem
        let colJ : Finset (Cells ν) := Finset.univ.filter (fun x : Cells ν => x.1.2 = j)
        have hcolJ_card : colJ.card = ν.1.diag.colLen j := by
          rw [ν.1.diag.colLen_eq_card]
          refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
          · intro x hx
            simp only [colJ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact YoungDiagram.mem_col_iff.mpr ⟨x.2, hx⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro x hx
            rw [YoungDiagram.mem_col_iff] at hx
            exact ⟨⟨x, hx.1⟩, by simp [colJ, hx.2], rfl⟩
        let S : Finset (Cells ν) := Finset.univ.filter (fun d : Cells ν => (g d).1.2 = j)
        have hS_card : S.card = colJ.card := by
          refine Finset.card_bij (fun d _ => g d) ?_ ?_ ?_
          · intro d hd; simp only [S, colJ, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢; exact hd
          · intro a _ b _ h; exact g.injective h
          · intro x hx
            simp only [colJ, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact ⟨g⁻¹ x, by simp [S, hx], by simp⟩
        let rowsS : Finset ℕ := S.image (fun d => d.1.1)
        have hsub : insert i (Finset.range (ν.1.diag.colLen j)) ⊆ rowsS := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_range] at hr
          simp only [rowsS, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hr with rfl | hr
          · exact ⟨c, rfl, hc⟩
          · rcases hhit r hr with ⟨d, hdr, hdg⟩
            exact ⟨d, hdg, hdr⟩
        have hcard_ins : (insert i (Finset.range (ν.1.diag.colLen j))).card =
            ν.1.diag.colLen j + 1 := by
          rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range]
        have hle := Finset.card_le_card hsub
        have himg_le : rowsS.card ≤ S.card := Finset.card_image_le
        omega
    -- Construct `p ∈ rowStab ν` sending `c ↦ (c.row, (g c).col)` and `q = g * p⁻¹ ∈ colStab ν`.
    have hmem : ∀ c : Cells ν, (c.1.1, (g c).1.2) ∈ ν.1.diag := fun c =>
      ν.1.mem_diag_iff.mpr (hcol_lt c.1.1 c rfl)
    let pFun : Cells ν → Cells ν := fun c => ⟨(c.1.1, (g c).1.2), hmem c⟩
    have hpInj : Function.Injective pFun := by
      intro a b hab
      have h1 : a.1.1 = b.1.1 := by simpa [pFun] using congrArg (fun x : Cells ν => x.1.1) hab
      have h2 : (g a).1.2 = (g b).1.2 := by simpa [pFun] using congrArg (fun x : Cells ν => x.1.2) hab
      by_contra hne
      exact hcol a b hne h1 h2
    let p : Equiv.Perm (Cells ν) := Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hpInj)
    have hp_mem : p ∈ rowStab ν := fun _ => rfl
    let q : Equiv.Perm (Cells ν) := g * p⁻¹
    have hq_mem : q ∈ colStab ν := by
      intro c
      have hpc : p (p⁻¹ c) = c := p.apply_symm_apply c
      have h2 : (g (p⁻¹ c)).1.2 = (p (p⁻¹ c)).1.2 := rfl
      rw [hpc] at h2
      exact h2
    exact ⟨q, hq_mem, p, hp_mem, by simp [q]⟩

lemma permCongr_swap_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a b : α) :
    e.permCongr (Equiv.swap a b) = Equiv.swap (e a) (e b) := by
  ext y
  simp only [Equiv.permCongr_apply]
  by_cases h1 : y = e a
  · subst h1; simp
  · by_cases h2 : y = e b
    · subst h2; simp
    · have h1' : e.symm y ≠ a := fun h => h1 (by rw [← h, e.apply_symm_apply])
      have h2' : e.symm y ≠ b := fun h => h2 (by rw [← h, e.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne h1' h2', e.apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Diagonal Von Neumann identity: `b_ν * g * a_ν` is a scalar multiple of `c_ν`. -/
lemma bElem_mul_perm_mul_aElem {n : ℕ} (ν : PartOf n) (g : Equiv.Perm (Fin n)) :
    ∃ s : ℂ, bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν = s • cElem ν := by
  let gC : Equiv.Perm (Cells ν) := (permCellEquiv ν).symm g
  have hgC : permCellEquiv ν gC = g := (permCellEquiv ν).apply_symm_apply g
  rcases perm_cells_decomp_or_swap ν gC with ⟨q, hq, p, hp, hqp⟩ | ⟨c₁, c₂, hne, hrow, hcol⟩
  · refine ⟨((Equiv.Perm.sign (permCellEquiv ν q) : ℤ) : ℂ), ?_⟩
    have hg : g = permCellEquiv ν q * permCellEquiv ν p := by rw [← map_mul, ← hqp, hgC]
    have hq_mem' : permCellEquiv ν q ∈ colStabFin ν := ⟨q, hq, rfl⟩
    have hp_mem' : permCellEquiv ν p ∈ rowStabFin ν := ⟨p, hp, rfl⟩
    rw [hg, map_mul, ← mul_assoc, bElem_mul_col_right ν hq_mem', smul_mul_assoc,
      smul_mul_assoc, mul_assoc, aElem_mul_row_left ν hp_mem']
    rfl
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    let tR : Equiv.Perm (Cells ν) := Equiv.swap c₁ c₂
    have htR : tR ∈ rowStab ν := by
      intro c
      by_cases h1 : c = c₁
      · subst h1; simp [tR, hrow]
      · by_cases h2 : c = c₂
        · subst h2; simp [tR, hrow]
        · simp [tR, Equiv.swap_apply_of_ne_of_ne h1 h2]
    let tC : Equiv.Perm (Cells ν) := Equiv.swap (gC c₁) (gC c₂)
    have htC : tC ∈ colStab ν := by
      intro c
      by_cases h1 : c = gC c₁
      · subst h1; simp [tC, hcol]
      · by_cases h2 : c = gC c₂
        · subst h2; simp [tC, hcol]
        · simp [tC, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hconj : tC * gC = gC * tR := by
      refine Equiv.ext fun c => ?_
      change Equiv.swap (gC c₁) (gC c₂) (gC c) = gC (Equiv.swap c₁ c₂ c)
      by_cases h1 : c = c₁
      · subst h1; simp
      · by_cases h2 : c = c₂
        · subst h2; simp
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
            Equiv.swap_apply_of_ne_of_ne (fun h => h1 (gC.injective h)) (fun h => h2 (gC.injective h))]
    have hsign : Equiv.Perm.sign (permCellEquiv ν tC) = -1 := by
      have hne' : gC c₁ ≠ gC c₂ := fun h => hne (gC.injective h)
      have h1 : permCellEquiv ν tC = Equiv.swap (cellEquiv ν (gC c₁)) (cellEquiv ν (gC c₂)) :=
        permCongr_swap_eq (cellEquiv ν) (gC c₁) (gC c₂)
      rw [h1, Equiv.Perm.sign_swap (fun h => hne' ((cellEquiv ν).injective h))]
    have hconjFin : permCellEquiv ν tC * g = g * permCellEquiv ν tR := by
      rw [← hgC, ← map_mul, ← map_mul, hconj]
    have htR_mem : permCellEquiv ν tR ∈ rowStabFin ν := ⟨tR, htR, rfl⟩
    have htC_mem : permCellEquiv ν tC ∈ colStabFin ν := ⟨tC, htC, rfl⟩
    have hneg : bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν =
        -(bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν) := by
      calc bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν
          = bElem ν * MonoidAlgebra.of ℂ _ g * (MonoidAlgebra.of ℂ _ (permCellEquiv ν tR) * aElem ν) := by
              rw [aElem_mul_row_left ν htR_mem]
        _ = bElem ν * MonoidAlgebra.of ℂ _ (g * permCellEquiv ν tR) * aElem ν := by
              rw [map_mul, ← mul_assoc (bElem ν * _), mul_assoc (bElem ν)]
        _ = bElem ν * MonoidAlgebra.of ℂ _ (permCellEquiv ν tC * g) * aElem ν := by
              rw [hconjFin]
        _ = (bElem ν * MonoidAlgebra.of ℂ _ (permCellEquiv ν tC)) * MonoidAlgebra.of ℂ _ g * aElem ν := by
              rw [map_mul, ← mul_assoc (bElem ν)]
        _ = -(bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν) := by
              rw [bElem_mul_col_right ν htC_mem, hsign]
              simp [neg_mul]
    have h2 : (2 : ℂ) • (bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν) = 0 := by
      rw [two_smul]; conv_lhs => rhs; rw [hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma cElem_mul_alg_mul_cElem {n : ℕ} (ν : PartOf n) (x : AlgSn n) :
    ∃ s : ℂ, cElem ν * x * cElem ν = s • cElem ν := by
  let y : AlgSn n := aElem ν * x * bElem ν
  have hterm : ∀ g : Equiv.Perm (Fin n), ∃ s : ℂ,
      bElem ν * MonoidAlgebra.of ℂ _ g * aElem ν = s • cElem ν :=
    fun g => bElem_mul_perm_mul_aElem ν g
  choose s hs using hterm
  refine ⟨∑ g : Equiv.Perm (Fin n), y.coeff g * s g, ?_⟩
  have h1 : cElem ν * x * cElem ν = bElem ν * y * aElem ν := by
    unfold cElem y; simp only [mul_assoc]
  rw [h1]
  conv_lhs => rw [algSn_eq_sum y]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hs g, smul_smul]

lemma cElem_sq_eq_smul {n : ℕ} (ν : PartOf n) :
    ∃ κ : ℂ, κ ≠ 0 ∧ cElem ν * cElem ν = κ • cElem ν := by
  obtain ⟨κ, hκ⟩ := cElem_mul_alg_mul_cElem ν 1
  rw [mul_one] at hκ
  refine ⟨κ, ?_, hκ⟩
  intro h0
  rw [h0, zero_smul] at hκ
  have hsq : LinearMap.mulRight ℂ (cElem ν) * LinearMap.mulRight ℂ (cElem ν) = 0 := by
    apply LinearMap.ext; intro x
    change (x * cElem ν) * cElem ν = 0
    rw [mul_assoc, hκ, mul_zero]
  have htr0 := trace_eq_zero_of_sq_eq_zero hsq
  rw [trace_mulRight_algSn, cElem_coeff_one, mul_one] at htr0
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) htr0

/-- **Unconditional irreducibility of `spechtRep ν`** for every `ν : PartOf n`. -/
instance spechtRep_isIrreducible {n : ℕ} (ν : PartOf n) :
    Representation.IsIrreducible (spechtRep ν) := by
  have hnt : Nontrivial (SpechtModule ν) :=
    ⟨⟨⟨cElem ν, ⟨1, one_mul _⟩⟩, 0, fun h => cElem_ne_zero ν (congrArg Subtype.val h)⟩⟩
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · obtain ⟨x, y, hxy⟩ := hnt
    have hx : x ∈ (⊥ : Subrepresentation (spechtRep ν)).toSubmodule := h ▸ trivial
    have hy : y ∈ (⊥ : Subrepresentation (spechtRep ν)).toSubmodule := h ▸ trivial
    change x ∈ (⊥ : Submodule ℂ (SpechtModule ν)) at hx
    change y ∈ (⊥ : Submodule ℂ (SpechtModule ν)) at hy
    rw [Submodule.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      have hex : ∃ w : SpechtModule ν, w ∈ W ∧ w ≠ 0 := by
        by_contra hall; push Not at hall
        apply hbot; ext v
        change v ∈ W.toSubmodule ↔ v ∈ (⊥ : Submodule ℂ (SpechtModule ν))
        rw [Submodule.mem_bot]
        exact ⟨hall v, fun h => h ▸ W.toSubmodule.zero_mem⟩
      obtain ⟨w, hwW, hwne⟩ := hex
      have hmulW : ∀ (z : AlgSn n) (v : SpechtModule ν), v ∈ W →
          (⟨z * v.1, by
            rcases v.2 with ⟨u, hu⟩
            change u * cElem ν = v.1 at hu
            exact ⟨z * u, by change (z * u) * cElem ν = z * v.1; rw [mul_assoc, hu]⟩⟩ :
            SpechtModule ν) ∈ W := by
        intro z v hv
        have hsum : (⟨z * v.1, by
            rcases v.2 with ⟨u, hu⟩
            change u * cElem ν = v.1 at hu
            exact ⟨z * u, by change (z * u) * cElem ν = z * v.1; rw [mul_assoc, hu]⟩⟩ :
            SpechtModule ν) =
            ∑ g : Equiv.Perm (Fin n), z.coeff g • spechtRep ν g v := by
          apply Subtype.ext
          conv_lhs => rw [algSn_eq_sum z]
          simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_mul, smul_mul_assoc]
          rfl
        rw [hsum]
        exact Submodule.sum_mem W.toSubmodule fun g _ =>
          W.toSubmodule.smul_mem (z.coeff g) (W.apply_mem_toSubmodule g hv)
      have hcz : cElem ν * (algStar w.1 * w.1) ≠ 0 := by
        intro h0
        rcases w.2 with ⟨y, hy⟩
        have hsq : (algStar w.1 * w.1) * (algStar w.1 * w.1) = 0 := by
          calc (algStar w.1 * w.1) * (algStar w.1 * w.1)
              = algStar w.1 * (y * cElem ν) * (algStar w.1 * w.1) := by
                  have : y * cElem ν = w.1 := hy; rw [this]
            _ = (algStar w.1 * y) * (cElem ν * (algStar w.1 * w.1)) := by simp only [mul_assoc]
            _ = 0 := by rw [h0, mul_zero]
        have htr := trace_eq_zero_of_sq_eq_zero (V := AlgSn n)
          (T := LinearMap.mulRight ℂ (algStar w.1 * w.1)) (by
            apply LinearMap.ext; intro x
            change (x * (algStar w.1 * w.1)) * (algStar w.1 * w.1) = 0
            rw [mul_assoc, hsq, mul_zero])
        rw [trace_mulRight_algSn] at htr
        have hne1 : (algStar w.1 * w.1).coeff 1 ≠ 0 :=
          algStar_mul_coeff_one_ne_zero (fun h => hwne (Subtype.ext h))
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) hne1 htr
      rcases w.2 with ⟨y, hy⟩
      have hy' : y * cElem ν = w.1 := hy
      obtain ⟨s, hs⟩ := cElem_mul_alg_mul_cElem ν (algStar w.1 * y)
      have heq : cElem ν * (algStar w.1 * w.1) = s • cElem ν := by
        rw [← hs, mul_assoc, mul_assoc, hy']
      have hsne : s ≠ 0 := by
        intro h0; rw [h0, zero_smul] at heq; exact hcz heq
      have hmem_sc : (⟨s • cElem ν, ⟨s • 1, by simp⟩⟩ : SpechtModule ν) ∈ W := by
        have h1 := hmulW (cElem ν * algStar w.1) w hwW
        convert h1 using 1
        apply Subtype.ext
        change s • cElem ν = (cElem ν * algStar w.1) * w.1
        rw [mul_assoc, heq]
      have hmem_c : (⟨cElem ν, ⟨1, one_mul _⟩⟩ : SpechtModule ν) ∈ W := by
        have h2 : s⁻¹ • (⟨s • cElem ν, ⟨s • 1, by simp⟩⟩ : SpechtModule ν) ∈ W :=
          W.toSubmodule.smul_mem s⁻¹ hmem_sc
        convert h2 using 1
        apply Subtype.ext
        change cElem ν = s⁻¹ • (s • cElem ν)
        rw [smul_smul, inv_mul_cancel₀ hsne, one_smul]
      ext v
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      change v ∈ W
      rcases v.2 with ⟨u, hu⟩
      have h3 := hmulW u ⟨cElem ν, ⟨1, one_mul _⟩⟩ hmem_c
      convert h3 using 1
      apply Subtype.ext
      exact hu.symm

/-- Dominance-order lemma: if no two cells in the same row of `ν` are sent by `f : Cells ν ≃ Cells μ`
to the same column of `μ`, then `∑_{i < k} ν.part i ≤ ∑_{i < k} μ.part i` for all `k`. -/
lemma dominance_of_no_row_col_collision {n : ℕ} (ν μ : PartOf n)
    (f : Cells ν ≃ Cells μ)
    (hno : ∀ c₁ c₂ : Cells ν, c₁ ≠ c₂ → c₁.1.1 = c₂.1.1 → (f c₁).1.2 ≠ (f c₂).1.2)
    (k : ℕ) :
    ∑ i ∈ Finset.range k, ν.1.part i ≤ ∑ i ∈ Finset.range k, μ.1.part i := by
  let topNu : Finset (Cells ν) := Finset.univ.filter (fun c : Cells ν => c.1.1 < k)
  have hcard_topNu : topNu.card = ∑ i ∈ Finset.range k, ν.1.part i := by
    have hbi : topNu = (Finset.range k).biUnion
        (fun i => Finset.univ.filter (fun c : Cells ν => c.1.1 = i)) := by
      ext c; simp [topNu]
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change (Finset.univ.filter (fun c : Cells ν => c.1.1 = i)).card = ν.1.diag.rowLen i
      rw [ν.1.diag.rowLen_eq_card]
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact YoungDiagram.mem_row_iff.mpr ⟨c.2, hc⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro c hc
        rw [YoungDiagram.mem_row_iff] at hc
        exact ⟨⟨c, hc.1⟩, by simp [hc.2], rfl⟩
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (h1.symm.trans h2)
  -- Partition `topNu` by the column `j = (f c).1.2` in `μ`, where `j < μ.1.part 0` (so `j ∈ range (μ.1.part 0)`).
  let M := μ.1.part 0
  have hcol_bound : ∀ c : Cells ν, (f c).1.2 < M := fun c =>
    (μ.1.mem_diag_iff.mp (f c).2).trans_le (μ.1.part_anti (Nat.zero_le _))
  -- For each column `j`, the fiber `S_j = {c ∈ topNu | (f c).1.2 = j}` has `S_j.card ≤ min k (μ.colLen j)`:
  -- (a) `S_j.card ≤ k` because `c ↦ c.1.1` is injective on `S_j` (by `hno`) into `range k`.
  -- (b) `S_j.card ≤ μ.colLen j` because `f` maps `S_j` injectively into column `j` of `μ`.
  have hfiber : ∀ j : ℕ,
      (topNu.filter (fun c => (f c).1.2 = j)).card ≤ min k (μ.1.diag.colLen j) := by
    intro j
    rw [le_min_iff]
    constructor
    · calc (topNu.filter (fun c => (f c).1.2 = j)).card
          = ((topNu.filter (fun c => (f c).1.2 = j)).image (fun c => c.1.1)).card := by
              symm
              refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
              simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
              by_contra hne
              exact hno a b hne hab (ha.2.trans hb.2.symm)
        _ ≤ (Finset.range k).card := Finset.card_le_card (by
              intro r hr
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
              exact Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2)
        _ = k := Finset.card_range k
    · rw [μ.1.diag.colLen_eq_card]
      calc (topNu.filter (fun c => (f c).1.2 = j)).card
          = ((topNu.filter (fun c => (f c).1.2 = j)).image (fun c => (f c).1)).card :=
              (Finset.card_image_of_injective _ (fun a b h => f.injective (Subtype.ext h))).symm
        _ ≤ (μ.1.diag.col j).card := Finset.card_le_card (by
              intro x hx
              obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
              exact YoungDiagram.mem_col_iff.mpr ⟨(f c).2, (Finset.mem_filter.mp hc).2⟩)
  -- Sum over `j ∈ range M`: `∑_{j < M} min k (μ.colLen j) = ∑_{i < k} μ.part i`!
  have hsum_min : ∑ j ∈ Finset.range M, min k (μ.1.diag.colLen j) =
      ∑ i ∈ Finset.range k, μ.1.part i := by
    -- Both sides count `{(i, j) ∈ μ.diag | i < k}`!
    let topMu : Finset (ℕ × ℕ) := μ.1.diag.cells.filter (fun p => p.1 < k)
    have hlhs : topMu.card = ∑ j ∈ Finset.range M, min k (μ.1.diag.colLen j) := by
      have hbi : topMu = (Finset.range M).biUnion
          (fun j => Finset.range (min k (μ.1.diag.colLen j)) ×ˢ {j}) := by
        ext ⟨i, j⟩
        simp only [topMu, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
        constructor
        · rintro ⟨hmem, hik⟩
          have hjM : j < M := (μ.1.mem_diag_iff.mp hmem).trans_le (μ.1.part_anti (Nat.zero_le _))
          have hic : i < μ.1.diag.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hmem
          exact ⟨j, hjM, lt_min hik hic, rfl⟩
        · rintro ⟨j', _, hi, rfl⟩
          exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr (lt_of_lt_of_le hi (min_le_right _ _)),
            lt_of_lt_of_le hi (min_le_left _ _)⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => by simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨_, _⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact hab (h1.2.symm.trans h2.2)
    have hrhs : topMu.card = ∑ i ∈ Finset.range k, μ.1.part i := by
      have hbi : topMu = (Finset.range k).biUnion
          (fun i => ({i} : Finset ℕ) ×ˢ Finset.range (μ.1.part i)) := by
        ext ⟨i, j⟩
        simp only [topMu, Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_product, Finset.mem_singleton, μ.1.mem_diag_iff]
        constructor
        · rintro ⟨hj, hi⟩; exact ⟨i, hi, rfl, hj⟩
        · rintro ⟨i', hi, rfl, hj⟩; exact ⟨hj, hi⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => by simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨_, _⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
        exact hab (h1.1.symm.trans h2.1)
    exact hlhs.symm.trans hrhs
  calc ∑ i ∈ Finset.range k, ν.1.part i
      = topNu.card := hcard_topNu.symm
    _ = ∑ j ∈ Finset.range M, (topNu.filter (fun c => (f c).1.2 = j)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext c
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun hc => ⟨(f c).1.2, hcol_bound c, hc, rfl⟩, fun ⟨_, _, hc, _⟩ => hc⟩
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hab (h1.2.symm.trans h2.2)
    _ ≤ ∑ j ∈ Finset.range M, min k (μ.1.diag.colLen j) := Finset.sum_le_sum fun j _ => hfiber j
    _ = ∑ i ∈ Finset.range k, μ.1.part i := hsum_min

/-- Off-diagonal vanishing: if `∃ k, ∑_{i < k} μ.part i < ∑_{i < k} ν.part i`, then
`a_ν * g * b_μ = 0` for every `g ∈ S_n`. -/
lemma aElem_mul_perm_mul_bElem_eq_zero {n : ℕ} {ν μ : PartOf n}
    (hdom : ∃ k, ∑ i ∈ Finset.range k, μ.1.part i < ∑ i ∈ Finset.range k, ν.1.part i)
    (g : Equiv.Perm (Fin n)) :
    aElem ν * MonoidAlgebra.of ℂ _ g * bElem μ = 0 := by
  let f : Cells ν ≃ Cells μ := (cellEquiv ν).trans (g⁻¹.trans (cellEquiv μ).symm)
  have hcoll : ∃ c₁ c₂ : Cells ν, c₁ ≠ c₂ ∧ c₁.1.1 = c₂.1.1 ∧ (f c₁).1.2 = (f c₂).1.2 := by
    by_contra hno
    push Not at hno
    obtain ⟨k, hk⟩ := hdom
    have hle := dominance_of_no_row_col_collision ν μ f hno k
    omega
  obtain ⟨c₁, c₂, hne, hrow, hcol⟩ := hcoll
  let tR : Equiv.Perm (Cells ν) := Equiv.swap c₁ c₂
  have htR : tR ∈ rowStab ν := by
    intro c
    by_cases h1 : c = c₁
    · subst h1; simp [tR, hrow]
    · by_cases h2 : c = c₂
      · subst h2; simp [tR, hrow]
      · simp [tR, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let tC : Equiv.Perm (Cells μ) := Equiv.swap (f c₁) (f c₂)
  have htC : tC ∈ colStab μ := by
    intro c
    by_cases h1 : c = f c₁
    · subst h1; simp [tC, hcol]
    · by_cases h2 : c = f c₂
      · subst h2; simp [tC, hcol]
      · simp [tC, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have h1R : permCellEquiv ν tR = Equiv.swap (cellEquiv ν c₁) (cellEquiv ν c₂) :=
    permCongr_swap_eq (cellEquiv ν) c₁ c₂
  have h1C : permCellEquiv μ tC = Equiv.swap (cellEquiv μ (f c₁)) (cellEquiv μ (f c₂)) :=
    permCongr_swap_eq (cellEquiv μ) (f c₁) (f c₂)
  have hf_val : ∀ c : Cells ν, cellEquiv μ (f c) = g⁻¹ (cellEquiv ν c) := fun c => by
    simp [f, Equiv.trans_apply]
  have hconjFin : permCellEquiv ν tR * g = g * permCellEquiv μ tC := by
    rw [h1R, h1C, hf_val, hf_val]
    have hswap : g * Equiv.swap (g⁻¹ (cellEquiv ν c₁)) (g⁻¹ (cellEquiv ν c₂)) * g⁻¹ =
        Equiv.swap (cellEquiv ν c₁) (cellEquiv ν c₂) := by
      have := permCongr_swap_eq g (g⁻¹ (cellEquiv ν c₁)) (g⁻¹ (cellEquiv ν c₂))
      simpa [Equiv.permCongr_def, Equiv.Perm.mul_def] using this
    calc Equiv.swap (cellEquiv ν c₁) (cellEquiv ν c₂) * g
        = (g * Equiv.swap (g⁻¹ (cellEquiv ν c₁)) (g⁻¹ (cellEquiv ν c₂)) * g⁻¹) * g := by rw [hswap]
      _ = g * Equiv.swap (g⁻¹ (cellEquiv ν c₁)) (g⁻¹ (cellEquiv ν c₂)) := by simp [mul_assoc]
  have hsign : Equiv.Perm.sign (permCellEquiv μ tC) = -1 := by
    have hne' : f c₁ ≠ f c₂ := fun h => hne (f.injective h)
    rw [h1C, Equiv.Perm.sign_swap (fun h => hne' ((cellEquiv μ).injective h))]
  have htR_mem : permCellEquiv ν tR ∈ rowStabFin ν := ⟨tR, htR, rfl⟩
  have htC_mem : permCellEquiv μ tC ∈ colStabFin μ := ⟨tC, htC, rfl⟩
  have hneg : aElem ν * MonoidAlgebra.of ℂ _ g * bElem μ =
      -(aElem ν * MonoidAlgebra.of ℂ _ g * bElem μ) := by
    calc aElem ν * MonoidAlgebra.of ℂ _ g * bElem μ
        = (aElem ν * MonoidAlgebra.of ℂ _ (permCellEquiv ν tR)) * MonoidAlgebra.of ℂ _ g * bElem μ := by
            rw [aElem_mul_row_right ν htR_mem]
      _ = aElem ν * MonoidAlgebra.of ℂ _ (permCellEquiv ν tR * g) * bElem μ := by
            rw [map_mul, ← mul_assoc (aElem ν)]
      _ = aElem ν * MonoidAlgebra.of ℂ _ (g * permCellEquiv μ tC) * bElem μ := by
            rw [hconjFin]
      _ = aElem ν * MonoidAlgebra.of ℂ _ g * (MonoidAlgebra.of ℂ _ (permCellEquiv μ tC) * bElem μ) := by
            rw [map_mul]; simp only [mul_assoc]
      _ = -(aElem ν * MonoidAlgebra.of ℂ _ g * bElem μ) := by
            rw [bElem_mul_col_left μ htC_mem, hsign]
            simp [mul_neg]
  have h2 : (2 : ℂ) • (aElem ν * MonoidAlgebra.of ℂ _ g * bElem μ) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Pairwise non-isomorphism of Specht modules**: `ν ≠ μ → IsEmpty (Equiv (spechtRep ν) (spechtRep μ))`. -/
theorem spechtRep_non_iso {n : ℕ} {ν μ : PartOf n} (hne : ν ≠ μ) :
    IsEmpty (Representation.Equiv (spechtRep ν) (spechtRep μ)) := by
  have hex : ∃ r, ν.1.part r ≠ μ.1.part r := by
    by_contra hall; push Not at hall
    exact hne (Subtype.ext (IntPartition.ext_part hall))
  let r := Nat.find hex
  have hr_ne : ν.1.part r ≠ μ.1.part r := Nat.find_spec hex
  have hr_eq : ∀ i < r, ν.1.part i = μ.1.part i := fun i hi =>
    Classical.not_not.mp (Nat.find_min hex hi)
  have hdir : ∀ (α β : PartOf n),
      (∃ k, ∑ i ∈ Finset.range k, β.1.part i < ∑ i ∈ Finset.range k, α.1.part i) →
      IsEmpty (Representation.Equiv (spechtRep α) (spechtRep β)) := by
    intro α β hdom
    refine ⟨fun φ => ?_⟩
    have hzero : ∀ x : AlgSn n, cElem α * x * cElem β = 0 := by
      intro x
      have hx : aElem α * x * bElem β = 0 := by
        conv_lhs => rw [algSn_eq_sum x]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_eq_zero fun g _ => ?_
        rw [mul_smul_comm, smul_mul_assoc, aElem_mul_perm_mul_bElem_eq_zero hdom g, smul_zero]
      unfold cElem
      calc bElem α * aElem α * x * (bElem β * aElem β)
          = bElem α * (aElem α * x * bElem β) * aElem β := by simp only [mul_assoc]
        _ = 0 := by rw [hx, mul_zero, zero_mul]
    obtain ⟨κ, hκne, hκ⟩ := cElem_sq_eq_smul α
    let vα : SpechtModule α := ⟨cElem α, ⟨1, one_mul _⟩⟩
    have hact : ∀ z : AlgSn n, ∀ v : SpechtModule α,
        (φ ⟨z * v.1, by
          rcases v.2 with ⟨u, hu⟩
          change u * cElem α = v.1 at hu
          exact ⟨z * u, by change (z * u) * cElem α = z * v.1; rw [mul_assoc, hu]⟩⟩).1 =
        z * (φ v).1 := by
      intro z v
      have h1 : (⟨z * v.1, by
          rcases v.2 with ⟨u, hu⟩
          change u * cElem α = v.1 at hu
          exact ⟨z * u, by change (z * u) * cElem α = z * v.1; rw [mul_assoc, hu]⟩⟩ :
          SpechtModule α) =
          ∑ g : Equiv.Perm (Fin n), z.coeff g • spechtRep α g v := by
        apply Subtype.ext
        conv_lhs => rw [algSn_eq_sum z]
        simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_mul, smul_mul_assoc]
        rfl
      rw [h1, map_sum]
      conv_rhs => rw [algSn_eq_sum z]
      rw [Finset.sum_mul]
      simp only [Submodule.coe_sum, map_smul, SetLike.val_smul, smul_mul_assoc]
      refine Finset.sum_congr rfl fun g _ => ?_
      change z.coeff g • (φ (spechtRep α g v)).1 = z.coeff g • (MonoidAlgebra.of ℂ _ g * (φ v).1)
      have hcomm : φ (spechtRep α g v) = spechtRep β g (φ v) := by
        simpa using LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g) v
      rw [hcomm]; rfl
    rcases (φ vα).2 with ⟨y, hy⟩
    have hy' : y * cElem β = (φ vα).1 := hy
    have hstep1 : κ • (φ vα).1 = cElem α * (φ vα).1 := by
      have hsq' : (⟨cElem α * vα.1, ⟨cElem α, rfl⟩⟩ : SpechtModule α) = κ • vα :=
        Subtype.ext hκ
      have := congrArg (fun x : SpechtModule β => x.1) (congrArg φ hsq')
      rw [map_smul, hact (cElem α) vα] at this
      exact this.symm
    have hstep2 : cElem α * (φ vα).1 = 0 := by
      rw [← hy', ← mul_assoc, hzero y]
    have hφ0 : φ vα = 0 := by
      apply Subtype.ext
      have h1 : κ • (φ vα).1 = 0 := hstep1.trans hstep2
      exact (smul_eq_zero.mp h1).resolve_left hκne
    have hvα0 : vα = 0 := φ.injective (hφ0.trans (map_zero φ).symm)
    exact cElem_ne_zero α (congrArg Subtype.val hvα0)
  rcases lt_or_gt_of_ne hr_ne with hlt | hgt
  · -- `ν.part r < μ.part r`, so `μ >_lex ν`!
    have hdom : ∃ k, ∑ i ∈ Finset.range k, ν.1.part i < ∑ i ∈ Finset.range k, μ.1.part i := by
      refine ⟨r + 1, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range r, ν.1.part i = ∑ i ∈ Finset.range r, μ.1.part i :=
        Finset.sum_congr rfl fun i hi => hr_eq i (Finset.mem_range.mp hi)
      omega
    exact ⟨fun φ => (hdir μ ν hdom).false φ.symm⟩
  · -- `μ.part r < ν.part r`, so `ν >_lex μ`!
    have hdom : ∃ k, ∑ i ∈ Finset.range k, μ.1.part i < ∑ i ∈ Finset.range k, ν.1.part i := by
      refine ⟨r + 1, ?_⟩
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hpre : ∑ i ∈ Finset.range r, μ.1.part i = ∑ i ∈ Finset.range r, ν.1.part i :=
        Finset.sum_congr rfl fun i hi => (hr_eq i (Finset.mem_range.mp hi)).symm
      omega
    exact hdir ν μ hdom

/-! ### 3. Class Functions, Frobenius Characteristic, Schur Basis, and Positivity -/

/-- The complex vector space of class functions on `S_n`. -/
def ClassFun (n : ℕ) : Submodule ℂ (Equiv.Perm (Fin n) → ℂ) where
  carrier := {f | ∀ g σ, f (g * σ * g⁻¹) = f σ}
  add_mem' {f₁ f₂} h₁ h₂ g σ := by simp [h₁ g σ, h₂ g σ]
  zero_mem' _ _ := rfl
  smul_mem' c {f} h g σ := by simp [h g σ]

lemma classFun_eq_of_isConj {n : ℕ} (f : ClassFun n) {σ τ : Equiv.Perm (Fin n)} (h : IsConj σ τ) :
    f.1 σ = f.1 τ := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (f.2 g σ).symm

/-- Linear isomorphism `ClassFun n ≃ₗ[ℂ] (Nat.Partition n → ℂ)` via `permPartition`. -/
noncomputable def classFunEquivPartFun (n : ℕ) : ClassFun n ≃ₗ[ℂ] (Nat.Partition n → ℂ) :=
  let lift : (Nat.Partition n → ℂ) →ₗ[ℂ] ClassFun n :=
    { toFun := fun φ => ⟨fun σ => φ (permPartition σ), fun g σ => congrArg φ (permPartition_conj g σ)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (LinearEquiv.ofBijective lift ⟨by
    intro φ₁ φ₂ h
    funext μ
    obtain ⟨σ, rfl⟩ := permPartition_surjective n μ
    exact congrFun (congrArg Subtype.val h) σ,
  by
    intro f
    refine ⟨fun μ => f.1 (Classical.choose (permPartition_surjective n μ)), ?_⟩
    apply Subtype.ext; funext σ
    have hconj : IsConj (Classical.choose (permPartition_surjective n (permPartition σ))) σ :=
      (permPartition_eq_iff_isConj _ _).mp
        (Classical.choose_spec (permPartition_surjective n (permPartition σ)))
    exact classFun_eq_of_isConj f hconj⟩).symm

lemma finrank_classFun (n : ℕ) : Module.finrank ℂ (ClassFun n) = Fintype.card (PartOf n) := by
  rw [(classFunEquivPartFun n).finrank_eq, Module.finrank_pi,
    Fintype.card_congr (partOfEquivNatPartition n)]

/-- The irreducible character `χ^ν` of `SpechtModule ν` as an element of `ClassFun n`. -/
noncomputable def spechtChar {n : ℕ} (ν : PartOf n) : ClassFun n :=
  ⟨(spechtRep ν).character, fun g σ => (spechtRep ν).char_conj σ g⟩

lemma spechtChar_orthonormal {n : ℕ} (ν μ : PartOf n) :
    (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      (spechtChar ν).1 σ * (spechtChar μ).1 σ⁻¹ = if ν = μ then 1 else 0 := by
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
    invertibleOfNonzero (by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have h := Representation.char_orthonormal (spechtRep ν) (spechtRep μ)
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
  change (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    (spechtRep ν).character σ * (spechtRep μ).character σ⁻¹ = _
  rw [h]
  by_cases hEq : ν = μ
  · subst hEq
    rw [ite_eq_left rfl, ite_eq_left ⟨Representation.Equiv.refl _⟩]
  · rw [ite_eq_right hEq, ite_eq_right (not_nonempty_iff.mpr (spechtRep_non_iso (Ne.symm hEq)))]

/-- `{χ^ν : ν ⊢ n}` is a `ℂ`-basis of `ClassFun n`. -/
noncomputable def spechtCharBasis (n : ℕ) : Module.Basis (PartOf n) ℂ (ClassFun n) := by
  haveI : Module.Finite ℂ (ClassFun n) := Module.Finite.equiv (classFunEquivPartFun n).symm
  have hli : LinearIndependent ℂ (spechtChar (n := n)) := by
    rw [linearIndependent_iff']
    intro s c hsum μ hμ
    have hval : ∀ σ, (∑ ν ∈ s, c ν * (spechtChar ν).1 σ) = 0 := fun σ => by
      have := congrFun (congrArg Subtype.val hsum) σ
      simpa [Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using this
    have hinner : (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        (∑ ν ∈ s, c ν * (spechtChar ν).1 σ) * (spechtChar μ).1 σ⁻¹ = 0 := by
      rw [Finset.sum_eq_zero fun σ _ => by rw [hval σ, zero_mul], mul_zero]
    simp_rw [Finset.sum_mul] at hinner
    rw [Finset.sum_comm, Finset.mul_sum] at hinner
    have hterm : ∀ ν ∈ s, (n.factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), c ν * (spechtChar ν).1 σ * (spechtChar μ).1 σ⁻¹ =
        if ν = μ then c ν else 0 := fun ν _ => by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [mul_left_comm, spechtChar_orthonormal ν μ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s μ, ite_eq_left hμ] at hinner
    exact hinner
  exact basisOfLinearIndependentOfCardEqFinrank' (spechtChar (n := n)) hli (finrank_classFun n).symm

/-- **Exact character expansion in Specht characters**: for EVERY finite-dimensional
complex `S_n`-representation `ρ`, its character expands with exact nonnegative integer
multiplicities `dim_ℂ Hom_{S_n}(S^ν, ρ)`. -/
theorem char_eq_sum_specht {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) :
    ρ.character = ∑ ν : PartOf n,
      (Module.finrank ℂ (Representation.IntertwiningMap (spechtRep ν) ρ) : ℂ) •
        (spechtRep ν).character := by
  let f : ClassFun n := ⟨ρ.character, fun g σ => ρ.char_conj σ g⟩
  let c : PartOf n → ℂ := (spechtCharBasis n).repr f
  have hrep : f = ∑ ν : PartOf n, c ν • spechtChar ν := by
    have h1 := ((spechtCharBasis n).sum_repr f).symm
    have h2 : ∀ ν : PartOf n, spechtCharBasis n ν = spechtChar ν := fun ν => by
      unfold spechtCharBasis
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) ν
    simpa [c, h2] using h1
  have hcoeff : ∀ μ : PartOf n,
      c μ = (Module.finrank ℂ (Representation.IntertwiningMap (spechtRep μ) ρ) : ℂ) := by
    intro μ
    let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
      invertibleOfNonzero (by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hmath := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (spechtRep μ) ρ
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmath
    rw [← hmath]
    have hval : ∀ σ, ρ.character σ = ∑ ν : PartOf n, c ν * (spechtChar ν).1 σ := fun σ => by
      have := congrFun (congrArg Subtype.val hrep) σ
      simpa [f, Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using this
    simp_rw [hval, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ ν : PartOf n, (n.factorial : ℂ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n), c ν * (spechtChar ν).1 σ * (spechtRep μ).character σ⁻¹ =
        if ν = μ then c ν else 0 := fun ν => by
      change (n.factorial : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n), c ν * (spechtChar ν).1 σ * (spechtChar μ).1 σ⁻¹ = _
      simp_rw [mul_assoc, ← Finset.mul_sum]
      rw [mul_left_comm, spechtChar_orthonormal ν μ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ν _ => hterm ν]
    simp
  funext σ
  have := congrFun (congrArg Subtype.val hrep) σ
  simpa [f, Submodule.coe_sum, Finset.sum_apply, hcoeff, spechtChar] using this

/-! ### 4. Frobenius Characteristic `frobChar` / `frobRep` and Schur Basis `{s_ν}` -/

/-- Frobenius characteristic of a function `f : S_n → ℂ`:
`Frob(f) = (1 / n!) ∑_{σ ∈ S_n} f(σ) p_{ρ(σ)} ∈ Λ_n`. -/
noncomputable def frobChar {n : ℕ} (f : Equiv.Perm (Fin n) → ℂ) : SymmFunc ℂ :=
  (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), f σ • pPerm (K := ℂ) σ

/-- Frobenius characteristic of a finite-dimensional complex `S_n`-representation. -/
noncomputable def frobRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) : SymmFunc ℂ :=
  frobChar ρ.character

/-- The **Schur function** `s_ν := Frob(S^ν) ∈ SymmFunc ℂ` for `ν : PartOf n`. -/
noncomputable def schur {n : ℕ} (ν : PartOf n) : SymmFunc ℂ :=
  frobRep (spechtRep ν)

lemma frobChar_mem_symmFuncDeg {n : ℕ} (f : Equiv.Perm (Fin n) → ℂ) :
    frobChar f ∈ SymmFuncDeg ℂ n :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ =>
    Submodule.smul_mem _ _ (pPerm_mem_symmFuncDeg σ))

lemma frobRep_mem_symmFuncDeg {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) :
    frobRep ρ ∈ SymmFuncDeg ℂ n :=
  frobChar_mem_symmFuncDeg _

lemma schur_mem_symmFuncDeg {n : ℕ} (ν : PartOf n) :
    schur ν ∈ SymmFuncDeg ℂ n :=
  frobRep_mem_symmFuncDeg _

lemma frobChar_add {n : ℕ} (f g : Equiv.Perm (Fin n) → ℂ) :
    frobChar (f + g) = frobChar f + frobChar g := by
  unfold frobChar
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

lemma frobChar_smul {n : ℕ} (c : ℂ) (f : Equiv.Perm (Fin n) → ℂ) :
    frobChar (c • f) = c • frobChar f := by
  unfold frobChar
  have h1 : ∀ σ : Equiv.Perm (Fin n), (c • f) σ • pPerm (K := ℂ) σ = c • (f σ • pPerm (K := ℂ) σ) :=
    fun σ => by simp [smul_smul]
  simp_rw [h1, ← Finset.smul_sum]
  rw [smul_comm]

lemma frobChar_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → ℂ) :
    frobChar (∑ i ∈ s, f i) = ∑ i ∈ s, frobChar (f i) := by
  unfold frobChar
  simp_rw [Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm, Finset.smul_sum]

/-- Frobenius characteristic is a `ℂ`-linear isomorphism `ClassFun n ≃ₗ[ℂ] SymmFuncDeg ℂ n`. -/
noncomputable def frobCharLinearEquiv (n : ℕ) : ClassFun n ≃ₗ[ℂ] SymmFuncDeg ℂ n :=
  let F : ClassFun n →ₗ[ℂ] SymmFuncDeg ℂ n :=
    { toFun := fun f => ⟨frobChar f.1, frobChar_mem_symmFuncDeg f.1⟩
      map_add' := fun f g => Subtype.ext (frobChar_add f.1 g.1)
      map_smul' := fun c f => Subtype.ext (frobChar_smul c f.1) }
  have hF_inj : Function.Injective F := by
    intro f₁ f₂ h
    have hsub : frobChar (f₁.1 - f₂.1) = 0 := by
      have h1 : frobChar f₁.1 = frobChar f₂.1 := congrArg Subtype.val h
      rw [sub_eq_add_neg, frobChar_add, show -f₂.1 = (-1 : ℂ) • f₂.1 by ext; simp,
        frobChar_smul, h1]; simp
    -- Extract the coefficient of `pPart μ` for every `μ : Nat.Partition n`!
    apply Subtype.ext; funext σ
    let μ := permPartition σ
    have hcoeff := congrArg (·.coeff (partToFinsupp μ)) hsub
    unfold frobChar at hcoeff
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_smul_apply, MvPolynomial.coeff_sum] at hcoeff
    simp only [AddMonoidAlgebra.coeff_smul_apply, pPerm, pPart, MvPolynomial.coeff_monomial, smul_eq_mul] at hcoeff
    have hfact_ne : (n.factorial : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hsum0 : ∑ τ : Equiv.Perm (Fin n),
        (f₁.1 τ - f₂.1 τ) * (if partToFinsupp (permPartition τ) = partToFinsupp μ then 1 else 0) = 0 :=
      (mul_eq_zero.mp hcoeff).resolve_left hfact_ne
    have hconst : ∑ τ : Equiv.Perm (Fin n),
        (f₁.1 τ - f₂.1 τ) * (if partToFinsupp (permPartition τ) = partToFinsupp μ then 1 else 0) =
        ((Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => permPartition τ = μ)).card : ℂ) *
          (f₁.1 σ - f₂.1 σ) := by
      have hite : ∀ τ : Equiv.Perm (Fin n),
          (f₁.1 τ - f₂.1 τ) * (if partToFinsupp (permPartition τ) = partToFinsupp μ then 1 else 0) =
          if permPartition τ = μ then f₁.1 σ - f₂.1 σ else 0 := fun τ => by
        by_cases hτ : permPartition τ = μ
        · have hconj : IsConj τ σ := (permPartition_eq_iff_isConj τ σ).mp hτ
          rw [ite_eq_left hτ, ite_eq_left (congrArg partToFinsupp hτ), mul_one,
            classFun_eq_of_isConj f₁ hconj, classFun_eq_of_isConj f₂ hconj]
        · rw [ite_eq_right hτ, ite_eq_right (fun h => hτ (partToFinsupp_injective n h)), mul_zero]
      simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum0
    have hcard_pos : 0 < (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => permPartition τ = μ)).card :=
      Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, rfl⟩⟩
    have hdiff0 : f₁.1 σ - f₂.1 σ = 0 :=
      (mul_eq_zero.mp hsum0).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos))
    exact sub_eq_zero.mp hdiff0
  haveI : Module.Finite ℂ (ClassFun n) := Module.Finite.equiv (classFunEquivPartFun n).symm
  haveI : Module.Finite ℂ (SymmFuncDeg ℂ n) := Module.Finite.of_basis (pPartBasis ℂ n)
  have hdim : Module.finrank ℂ (ClassFun n) = Module.finrank ℂ (SymmFuncDeg ℂ n) := by
    rw [finrank_classFun, finrank_symmFuncDeg, Fintype.card_congr (partOfEquivNatPartition n)]
  LinearEquiv.ofBijective F ⟨hF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hF_inj⟩

/-- **The Schur basis `{s_ν : ν ⊢ n}` of `SymmFuncDeg ℂ n`!** -/
noncomputable def schurBasis (n : ℕ) : Module.Basis (PartOf n) ℂ (SymmFuncDeg ℂ n) :=
  (spechtCharBasis n).map (frobCharLinearEquiv n)

lemma schurBasis_apply {n : ℕ} (ν : PartOf n) :
    (schurBasis n ν).1 = schur ν := by
  have h1 : spechtCharBasis n ν = spechtChar ν := by
    unfold spechtCharBasis
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) ν
  change (frobCharLinearEquiv n (spechtCharBasis n ν)).1 = schur ν
  rw [h1]
  rfl

lemma schur_linearIndependent (n : ℕ) : LinearIndependent ℂ (schur (n := n)) := by
  have h := (schurBasis n).linearIndependent.map' (SymmFuncDeg ℂ n).subtype (Submodule.ker_subtype _)
  have heq : (fun ν : PartOf n => ((schurBasis n) ν).1) = schur := funext schurBasis_apply
  simpa [Function.comp_def, heq] using h

/-- **Schur positivity of EVERY finite-dimensional complex `S_n`-representation**:
`Frob(ρ) = ∑_{ν ⊢ n} mult(ν, ρ) · s_ν` with `mult(ν, ρ) = dim_ℂ Hom_{S_n}(S^ν, ρ) ∈ ℕ`. -/
theorem frobRep_eq_sum_schur {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) :
    frobRep ρ = ∑ ν : PartOf n,
      (Module.finrank ℂ (Representation.IntertwiningMap (spechtRep ν) ρ) : ℂ) • schur ν := by
  unfold frobRep schur
  rw [char_eq_sum_specht ρ, frobChar_sum]
  refine Finset.sum_congr rfl fun ν _ => frobChar_smul _ _

lemma frobRep_iso {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {ρ : Representation ℂ (Equiv.Perm (Fin n)) V}
    {σ : Representation ℂ (Equiv.Perm (Fin n)) W}
    (φ : Representation.Equiv ρ σ) : frobRep ρ = frobRep σ := by
  unfold frobRep; rw [Representation.char_iso φ]

lemma frobRep_subsingleton {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [Subsingleton V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) :
    frobRep ρ = 0 := by
  unfold frobRep frobChar
  have htr : ∀ g, ρ.character g = 0 := fun g => by
    unfold Representation.character
    have h0 : ρ g = 0 := Subsingleton.elim _ _
    rw [h0, map_zero]
  simp [htr]

/-- Trace additivity on a short exact sequence `0 → U → V → W → 0` of `ℂ`-vector spaces
intertwining endomorphisms `f_U, f_V, f_W`. -/
lemma trace_shortExact {U V W : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (fU : Module.End ℂ U) (fV : Module.End ℂ V) (fW : Module.End ℂ W)
    (hcommU : ∀ u, fV (i u) = i (fU u))
    (hcommW : ∀ v, p (fV v) = fW (p v)) :
    LinearMap.trace ℂ V fV = LinearMap.trace ℂ U fU + LinearMap.trace ℂ W fW := by
  -- Choose a `ℂ`-linear section `s : W →ₗ[ℂ] V` of `p`, giving `V ≃ₗ[ℂ] U × W`!
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hs_apply : ∀ w, p (s w) = w := fun w => LinearMap.congr_fun hs w
  let e : (U × W) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective
      ({ toFun := fun x : U × W => i x.1 + s x.2
         map_add' := fun x y => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
         map_smul' := fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add] } :
         (U × W) →ₗ[ℂ] V)
      ⟨by
        rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h
        dsimp at h
        have hw : w₁ = w₂ := by
          have hp1 := congrArg p h
          have hi1 : p (i u₁) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i u₁)
          have hi2 : p (i u₂) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i u₂)
          simp only [map_add, hi1, hi2, zero_add, hs_apply] at hp1
          exact hp1
        subst hw
        have hu : i u₁ = i u₂ := add_right_cancel h
        exact Prod.ext (hi hu) rfl,
       by
        intro v
        have hker : v - s (p v) ∈ LinearMap.ker p := by
          rw [LinearMap.mem_ker, map_sub, hs_apply, sub_self]
        rw [← hex] at hker
        obtain ⟨u, hu⟩ := hker
        exact ⟨(u, p v), by dsimp; rw [hu, sub_add_cancel]⟩⟩
  let bU := Module.Basis.ofVectorSpace ℂ U
  let bW := Module.Basis.ofVectorSpace ℂ W
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ U) := Module.Finite.finite_basis bU
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ W) := Module.Finite.finite_basis bW
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ U)
  let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ W)
  let bV := (bU.prod bW).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ bV, LinearMap.trace_eq_matrix_trace ℂ bU,
    LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]
  have hbU_val : ∀ iu, bV (Sum.inl iu) = i (bU iu) := fun iu => by
    simp only [bV, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl]
    change i (bU iu) + s 0 = i (bU iu)
    simp
  have hbW_val : ∀ iw, bV (Sum.inr iw) = s (bW iw) := fun iw => by
    simp only [bV, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr]
    change i 0 + s (bW iw) = s (bW iw)
    simp
  have hbV_repr_inl : ∀ v iu, bV.repr v (Sum.inl iu) = bU.repr (e.symm v).1 iu := fun v iu => by
    simp [bV]
  have hbV_repr_inr : ∀ v iw, bV.repr v (Sum.inr iw) = bW.repr (e.symm v).2 iw := fun v iw => by
    simp [bV]
  congr 1
  · refine Finset.sum_congr rfl fun iu _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      hbU_val, hcommU, hbV_repr_inl]
    have hpre : e.symm (i (fU (bU iu))) = (fU (bU iu), 0) := by
      apply e.injective; rw [e.apply_symm_apply]
      change i (fU (bU iu)) = i (fU (bU iu)) + s 0; simp
    rw [hpre]
  · refine Finset.sum_congr rfl fun iw _ => ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      hbW_val, hbV_repr_inr]
    have hpre2 : (e.symm (fV (s (bW iw)))).2 = fW (bW iw) := by
      have h1 := congrArg p (e.apply_symm_apply (fV (s (bW iw))))
      have hker : p (i (e.symm (fV (s (bW iw)))).1) = 0 :=
        LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self i _)
      change p (i (e.symm (fV (s (bW iw)))).1 + s (e.symm (fV (s (bW iw)))).2) = p (fV (s (bW iw))) at h1
      rw [map_add, hker, zero_add, hs_apply, hcommW, hs_apply] at h1
      exact h1
    rw [hpre2]

/-- Additivity of Frobenius characteristic on a short exact sequence of `S_n`-representations. -/
theorem frobRep_shortExact {n : ℕ} {U V W : Type*}
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    {ρU : Representation ℂ (Equiv.Perm (Fin n)) U}
    {ρV : Representation ℂ (Equiv.Perm (Fin n)) V}
    {ρW : Representation ℂ (Equiv.Perm (Fin n)) W}
    (i : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (hcommU : ∀ g u, ρV g (i u) = i (ρU g u))
    (hcommW : ∀ g v, p (ρV g v) = ρW g (p v)) :
    frobRep ρV = frobRep ρU + frobRep ρW := by
  unfold frobRep
  rw [← frobChar_add]
  congr 1; funext g
  exact trace_shortExact i p hi hp hex (ρU g) (ρV g) (ρW g) (hcommU g) (hcommW g)

/-- **Euler characteristic of an exact sequence `0 → V_0 → V_1 → ⋯ → V_m → 0` of
finite-dimensional `S_n`-representations** vanishes! -/
theorem frobRep_exact_complex {n : ℕ} {m : ℕ} (V : Fin (m + 1) → Type*)
    [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)] [∀ k, Module.Finite ℂ (V k)]
    (ρ : ∀ k, Representation ℂ (Equiv.Perm (Fin n)) (V k))
    (δ : ∀ k : Fin m, V k.castSucc →ₗ[ℂ] V k.succ)
    (hδ_eq : ∀ (k : Fin m) (g : Equiv.Perm (Fin n)) (v : V k.castSucc),
      δ k (ρ k.castSucc g v) = ρ k.succ g (δ k v))
    (hinj : ∀ (h0 : 0 < m), Function.Injective (δ ⟨0, h0⟩))
    (hsurj : ∀ (hm : 0 < m), Function.Surjective (δ ⟨m - 1, by omega⟩))
    (hzero_of_m0 : m = 0 → Subsingleton (V 0))
    (hex : ∀ (k : ℕ) (hk : k + 1 < m),
      LinearMap.range (δ ⟨k, by omega⟩) = LinearMap.ker (δ ⟨k + 1, hk⟩)) :
    ∑ k : Fin (m + 1), (-1 : ℂ) ^ k.1 • frobRep (ρ k) = 0 := by
  cases m with
  | zero =>
    have := hzero_of_m0 rfl
    simp [frobRep_subsingleton]
  | succ m' =>
    let kerRep : ∀ k : Fin (m' + 1),
        Representation ℂ (Equiv.Perm (Fin n)) (LinearMap.ker (δ k)) := fun k =>
      { toFun := fun g =>
          { toFun := fun v => ⟨ρ k.castSucc g v.1, by
              rw [LinearMap.mem_ker, hδ_eq k g v.1, LinearMap.mem_ker.mp v.2, map_zero]⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        map_one' := by ext v; simp
        map_mul' := fun _ _ => by ext v; simp [map_mul] }
    let ranRep : ∀ k : Fin (m' + 1),
        Representation ℂ (Equiv.Perm (Fin n)) (LinearMap.range (δ k)) := fun k =>
      { toFun := fun g =>
          { toFun := fun v => ⟨ρ k.succ g v.1, by
              obtain ⟨x, hx⟩ := v.2
              exact ⟨ρ k.castSucc g x, by rw [hδ_eq k g x, hx]⟩⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        map_one' := by ext v; simp
        map_mul' := fun _ _ => by ext v; simp [map_mul] }
    have hsplit : ∀ k : Fin (m' + 1),
        frobRep (ρ k.castSucc) = frobRep (kerRep k) + frobRep (ranRep k) := fun k =>
      frobRep_shortExact (LinearMap.ker (δ k)).subtype (LinearMap.rangeRestrict (δ k))
        Subtype.val_injective (LinearMap.surjective_rangeRestrict (δ k))
        (by
          ext x
          simp [LinearMap.mem_ker])
        (fun _ _ => rfl)
        (fun g v => Subtype.ext (hδ_eq k g v))
    let b : ℕ → SymmFunc ℂ := fun j =>
      if hj : j < m' + 1 then frobRep (kerRep ⟨j, hj⟩)
      else if j = m' + 1 then frobRep (ρ (Fin.last (m' + 1)))
      else 0
    have hb0 : b 0 = 0 := by
      simp only [b, Nat.zero_lt_succ, ↓reduceDIte]
      have : Subsingleton (LinearMap.ker (δ ⟨0, Nat.zero_lt_succ m'⟩)) := by
        refine ⟨fun x y => Subtype.ext ?_⟩
        apply hinj (Nat.zero_lt_succ m')
        rw [LinearMap.mem_ker.mp x.2, LinearMap.mem_ker.mp y.2]
      exact frobRep_subsingleton _
    have hbm : b (m' + 1) = frobRep (ρ (Fin.last (m' + 1))) := by
      simp [b]
    have hEqFrob : ∀ a₁ a₂ : Fin (m' + 2), a₁ = a₂ → frobRep (ρ a₁) = frobRep (ρ a₂) := by
      rintro a₁ _ rfl; rfl
    have hran : ∀ k : Fin (m' + 1), frobRep (ranRep k) = b (k.1 + 1) := by
      intro k
      by_cases hk : k.1 + 1 < m' + 1
      · simp only [b, hk, ↓reduceDIte]
        have heq_sub : LinearMap.range (δ k) = LinearMap.ker (δ ⟨k.1 + 1, hk⟩) := hex k.1 hk
        let φ : Representation.Equiv (ranRep k) (kerRep ⟨k.1 + 1, hk⟩) :=
          { toLinearEquiv := LinearEquiv.ofEq _ _ heq_sub
            isIntertwining' := fun g => LinearMap.ext fun v => Subtype.ext rfl }
        exact frobRep_iso φ
      · have hkeq : k.1 = m' := by omega
        have hk1 : k.1 + 1 = m' + 1 := by omega
        rw [hk1, hbm]
        have hk_last : k = ⟨m' + 1 - 1, by omega⟩ := Fin.ext (by simp [hkeq])
        have hsurjk : Function.Surjective (δ k) := by
          rw [hk_last]; exact hsurj (Nat.zero_lt_succ m')
        have htop : LinearMap.range (δ k) = ⊤ := LinearMap.range_eq_top.mpr hsurjk
        have hks : k.succ = Fin.last (m' + 1) := Fin.ext (by simp [hkeq])
        have hbij : Function.Bijective (LinearMap.range (δ k)).subtype :=
          ⟨Subtype.val_injective, fun y => ⟨⟨y, htop.symm ▸ trivial⟩, rfl⟩⟩
        let φ₁ : Representation.Equiv (ranRep k) (ρ k.succ) :=
          { toLinearEquiv := LinearEquiv.ofBijective (LinearMap.range (δ k)).subtype hbij
            isIntertwining' := fun _ => LinearMap.ext fun _ => rfl }
        rw [frobRep_iso φ₁]
        exact hEqFrob _ _ hks
    have hterm : ∀ k : Fin (m' + 1),
        (-1 : ℂ) ^ k.1 • frobRep (ρ k.castSucc) =
          (-1 : ℂ) ^ k.1 • b k.1 - (-1 : ℂ) ^ (k.1 + 1) • b (k.1 + 1) := by
      intro k
      have hbk : frobRep (kerRep k) = b k.1 := by
        simp only [b, dite_eq_left k.2]
      rw [hsplit k, hbk, hran k, smul_add, pow_succ (-1 : ℂ) k.1, mul_neg, mul_one,
        neg_smul, sub_neg_eq_add]
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.val_castSucc, hterm]
    have hsum_range :
        ∑ k : Fin (m' + 1), ((-1 : ℂ) ^ k.1 • b k.1 - (-1 : ℂ) ^ (k.1 + 1) • b (k.1 + 1)) =
        ∑ k ∈ Finset.range (m' + 1), ((-1 : ℂ) ^ k • b k - (-1 : ℂ) ^ (k + 1) • b (k + 1)) :=
      Fin.sum_univ_eq_sum_range (fun k => (-1 : ℂ) ^ k • b k - (-1 : ℂ) ^ (k + 1) • b (k + 1)) _
    rw [hsum_range, Finset.sum_range_sub' (fun k => (-1 : ℂ) ^ k • b k) (m' + 1), hb0,
      smul_zero, zero_sub, Fin.val_last, ← hbm, neg_add_cancel]

/-! ### 5. Parabolic Induction Product Formula `Frob(Ind(⊠ V_B)) = ∏ Frob(V_B)` -/

/-- A label allocation of `Fin n` to the blocks of `π : SetPart r` with given block sizes `m B`. -/
abbrev LabelAlloc {r : ℕ} (π : SetPart r) (m : Finset (Fin r) → ℕ) (n : ℕ) :=
  {L : π.parts → Finset (Fin n) //
    (∀ B, (L B).card = m B.1) ∧
    (∀ B₁ B₂, B₁ ≠ B₂ → Disjoint (L B₁) (L B₂)) ∧
    Finset.univ.biUnion L = Finset.univ}

noncomputable instance instFintypeLabelAlloc {r n : ℕ} (π : SetPart r) (m : Finset (Fin r) → ℕ) :
    Fintype (LabelAlloc π m n) :=
  inferInstance

instance instFinitePiTensorProduct {ι : Type*} [Finite ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)] :
    Module.Finite ℂ (⨂[ℂ] i, V i) := by
  let b : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i) :=
    fun i => Module.Basis.ofVectorSpace ℂ (V i)
  have : ∀ i, Finite (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
    fun i => Module.Finite.finite_basis (b i)
  exact Module.Finite.of_basis (_root_.Basis.piTensorProduct b)

/-- Canonical `S_n`-action on `LabelAlloc π m n`: `(g · L)_B = g(L_B)`. -/
abbrev actLabelAlloc {r : ℕ} {π : SetPart r} {m : Finset (Fin r) → ℕ} {n : ℕ}
    (g : Equiv.Perm (Fin n)) (L : LabelAlloc π m n) : LabelAlloc π m n :=
  ⟨fun B => (L.1 B).map g.toEmbedding,
   fun B => by rw [Finset.card_map]; exact L.2.1 B,
   fun B₁ B₂ hne => by
     rw [Finset.disjoint_left]
     intro x h1 h2
     obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h1
     obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp h2
     exact Finset.disjoint_left.mp (L.2.2.1 B₁ B₂ hne) ha (g.injective hba ▸ hb),
   by
     ext x
     simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
       Equiv.coe_toEmbedding, iff_true]
     have hx : g⁻¹ x ∈ Finset.univ.biUnion L.1 := by rw [L.2.2.2]; exact Finset.mem_univ _
     obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hx
     exact ⟨B, g⁻¹ x, hB, by simp⟩⟩

/-- Induced `S_n`-representation on `Π_{L ∈ LabelAlloc} ⨂_{B ∈ π} V_B`:
fixing a reference allocation `L₀` and canonical bijections `e_L : ∀ B, Fin (m B) ≃ L B`,
each `g ∈ S_n` permutes allocations `L ↦ g · L` and acts on each tensor factor `V_B` by the
induced permutation `e_{g·L, B}⁻¹ ∘ g ∘ e_{L, B} ∈ S_{m B}`! -/
noncomputable def indBoxProdRep {r n : ℕ} (π : SetPart r) (m : Finset (Fin r) → ℕ)
    (V : π.parts → Type)
    [∀ B, AddCommGroup (V B)] [∀ B, Module ℂ (V B)] [∀ B, Module.Finite ℂ (V B)]
    (ρ : ∀ B : π.parts, Representation ℂ (Equiv.Perm (Fin (m B.1))) (V B))
    (eL : ∀ (L : LabelAlloc π m n) (B : π.parts), Fin (m B.1) ≃ L.1 B) :
    Representation ℂ (Equiv.Perm (Fin n))
      (LabelAlloc π m n → ⨂[ℂ] B : π.parts, V B) where
  toFun g :=
    let permB : ∀ (L : LabelAlloc π m n) (B : π.parts), Equiv.Perm (Fin (m B.1)) :=
      fun L B =>
        (eL L B).trans
          ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
             invFun := fun y => ⟨g⁻¹ y.1, by
               obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
               have : g⁻¹ y.1 = a := by rw [← hay]; simp
               rwa [this]⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ (actLabelAlloc g L).1 B)
        |>.trans (eL (actLabelAlloc g L) B).symm
    { toFun := fun f L =>
        PiTensorProduct.map (fun B => ρ B (permB (actLabelAlloc g⁻¹ L) B))
          (f (actLabelAlloc g⁻¹ L))
      map_add' := fun f₁ f₂ => by funext L; exact map_add _ _ _
      map_smul' := fun c f => by
        funext L
        exact map_smul (PiTensorProduct.map (fun B => ρ B (permB (actLabelAlloc g⁻¹ L) B)))
          c (f (actLabelAlloc g⁻¹ L)) }
  map_one' := by
    apply LinearMap.ext; intro f; funext L
    have hsymm1 : ∀ x : Fin n, (Equiv.symm (1 : Equiv.Perm (Fin n))) x = x := fun _ => rfl
    have hact : actLabelAlloc (1 : Equiv.Perm (Fin n))⁻¹ L = L := by
      apply Subtype.ext; funext B; ext x
      simp [hsymm1]
    rw [one_apply_eq_self]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hperm : ∀ B,
        ((eL (actLabelAlloc 1⁻¹ L) B).trans
          ({ toFun := fun x => ⟨(1 : Equiv.Perm (Fin n)) x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
             invFun := fun y => ⟨(1 : Equiv.Perm (Fin n))⁻¹ y.1, by
               obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
               have : (1 : Equiv.Perm (Fin n))⁻¹ y.1 = a := by rw [← hay]; simp
               rwa [this]⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) } :
               (actLabelAlloc 1⁻¹ L).1 B ≃ (actLabelAlloc 1 (actLabelAlloc 1⁻¹ L)).1 B)).trans
          (eL (actLabelAlloc 1 (actLabelAlloc 1⁻¹ L)) B).symm = 1 := by
      intro B
      have hact1 : actLabelAlloc (1 : Equiv.Perm (Fin n)) (actLabelAlloc 1⁻¹ L) = L := by
        apply Subtype.ext; funext B'; ext x
        simp [hsymm1]
      ext i
      have h1 : ∀ (L₁ L₂ : LabelAlloc π m n) (hL : L₁ = L₂),
          (eL L₁ B i).1 = (eL L₂ B i).1 := by rintro L₁ _ rfl; rfl
      have h2 : (eL (actLabelAlloc 1 (actLabelAlloc 1⁻¹ L)) B).symm
          ⟨(eL (actLabelAlloc 1⁻¹ L) B i).1, by
            rw [show actLabelAlloc 1 (actLabelAlloc 1⁻¹ L) = L from hact1,
              show actLabelAlloc 1⁻¹ L = L from hact]; exact (eL L B i).2⟩ = i := by
        apply (eL (actLabelAlloc 1 (actLabelAlloc 1⁻¹ L)) B).injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        exact (h1 _ _ hact).trans (h1 _ _ hact1).symm
      exact congrArg Fin.val h2
    have hmap : PiTensorProduct.map (fun B => ρ B 1) = LinearMap.id := by
      ext v; simp
    have hfun : (fun B => ρ B (((eL (actLabelAlloc 1⁻¹ L) B).trans
        ({ toFun := fun x => ⟨(1 : Equiv.Perm (Fin n)) x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
           invFun := fun y => ⟨(1 : Equiv.Perm (Fin n))⁻¹ y.1, by
             obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
             have : (1 : Equiv.Perm (Fin n))⁻¹ y.1 = a := by rw [← hay]; simp
             rwa [this]⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp) } :
             (actLabelAlloc 1⁻¹ L).1 B ≃ (actLabelAlloc 1 (actLabelAlloc 1⁻¹ L)).1 B)).trans
        (eL (actLabelAlloc 1 (actLabelAlloc 1⁻¹ L)) B).symm)) = (fun B => ρ B 1) :=
      funext fun B => congrArg (ρ B) (hperm B)
    rw [hfun, hmap, LinearMap.id_apply, hact]
  map_mul' := fun g₁ g₂ => by
    apply LinearMap.ext; intro f; funext L
    rw [mul_apply_eq_comp]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hact_comp : ∀ (a b : Equiv.Perm (Fin n)) (M : LabelAlloc π m n),
        actLabelAlloc a (actLabelAlloc b M) = actLabelAlloc (a * b) M := fun a b M => by
      apply Subtype.ext; funext B; ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨b z, ⟨z, hz, rfl⟩, rfl⟩
    have hinv : actLabelAlloc g₂⁻¹ (actLabelAlloc g₁⁻¹ L) = actLabelAlloc (g₁ * g₂)⁻¹ L := by
      rw [hact_comp, mul_inv_rev]
    have hsubst : ∀ (M₁ M₂ : LabelAlloc π m n), M₁ = M₂ →
        PiTensorProduct.map (fun B => ρ B
          (((eL M₁ B).trans
            ({ toFun := fun x => ⟨g₂ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
               invFun := fun y => ⟨g₂⁻¹ y.1, by
                 obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
                 have : g₂⁻¹ y.1 = a := by rw [← hay]; simp
                 rwa [this]⟩
               left_inv := fun x => Subtype.ext (by simp)
               right_inv := fun y => Subtype.ext (by simp) } : M₁.1 B ≃ (actLabelAlloc g₂ M₁).1 B)).trans
            (eL (actLabelAlloc g₂ M₁) B).symm)) (f M₁) =
        PiTensorProduct.map (fun B => ρ B
          (((eL M₂ B).trans
            ({ toFun := fun x => ⟨g₂ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
               invFun := fun y => ⟨g₂⁻¹ y.1, by
                 obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
                 have : g₂⁻¹ y.1 = a := by rw [← hay]; simp
                 rwa [this]⟩
               left_inv := fun x => Subtype.ext (by simp)
               right_inv := fun y => Subtype.ext (by simp) } : M₂.1 B ≃ (actLabelAlloc g₂ M₂).1 B)).trans
            (eL (actLabelAlloc g₂ M₂) B).symm)) (f M₂) := by
      rintro M₁ _ rfl; rfl
    rw [hsubst _ _ hinv]
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    congr 2
    funext B
    rw [← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    ext i
    simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, Equiv.coe_fn_mk]
    have hsub : ∀ (M₁ M₂ : LabelAlloc π m n) (hM : M₁ = M₂) (y : Fin n) (h₁ : y ∈ M₁.1 B) (h₂ : y ∈ M₂.1 B),
        (eL M₁ B).symm ⟨y, h₁⟩ = (eL M₂ B).symm ⟨y, h₂⟩ := by
      rintro M₁ _ rfl _ _ _; rfl
    have h2 : actLabelAlloc g₂ (actLabelAlloc (g₁ * g₂)⁻¹ L) = actLabelAlloc g₁⁻¹ L := by
      rw [hact_comp, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    have h3 : (eL (actLabelAlloc g₁⁻¹ L) B ((eL (actLabelAlloc g₂ (actLabelAlloc (g₁ * g₂)⁻¹ L)) B).symm
        ⟨g₂ (eL (actLabelAlloc (g₁ * g₂)⁻¹ L) B i).1,
          Finset.mem_map.mpr ⟨_, (eL _ B i).2, rfl⟩⟩)).1 =
        g₂ (eL (actLabelAlloc (g₁ * g₂)⁻¹ L) B i).1 := by
      have := hsub (actLabelAlloc g₂ (actLabelAlloc (g₁ * g₂)⁻¹ L)) (actLabelAlloc g₁⁻¹ L) h2
        (g₂ (eL (actLabelAlloc (g₁ * g₂)⁻¹ L) B i).1)
        (Finset.mem_map.mpr ⟨_, (eL _ B i).2, rfl⟩)
        (by rw [← h2]; exact Finset.mem_map.mpr ⟨_, (eL _ B i).2, rfl⟩)
      rw [this, Equiv.apply_symm_apply]
    have h4 := hsub (actLabelAlloc (g₁ * g₂) (actLabelAlloc (g₁ * g₂)⁻¹ L))
      (actLabelAlloc g₁ (actLabelAlloc g₁⁻¹ L)) (by rw [hact_comp, hact_comp]; simp)
      (g₁ (g₂ (eL (actLabelAlloc (g₁ * g₂)⁻¹ L) B i).1))
      (Finset.mem_map.mpr ⟨_, (eL _ B i).2, rfl⟩)
      (by rw [← h3]; exact Finset.mem_map.mpr ⟨_, (eL _ B _).2, rfl⟩)
    exact congrArg Fin.val (by convert h4 using 2; exact Subtype.ext (by simp [h3]))

/-- Helper: trace of `PiTensorProduct.map f` equals `∏ i, trace (f i)`. -/
lemma trace_piTensorProduct_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, Module.Finite ℂ (V i)]
    (f : ∀ i, Module.End ℂ (V i)) :
    LinearMap.trace ℂ (⨂[ℂ] i, V i) (PiTensorProduct.map f) =
      ∏ i : ι, LinearMap.trace ℂ (V i) (f i) := by
  let b : ∀ i, Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ (V i)) ℂ (V i) :=
    fun i => Module.Basis.ofVectorSpace ℂ (V i)
  have : ∀ i, Finite (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
    fun i => Module.Finite.finite_basis (b i)
  let _ : ∀ i, Fintype (Module.Basis.ofVectorSpaceIndex ℂ (V i)) :=
    fun i => Fintype.ofFinite _
  let bt := _root_.Basis.piTensorProduct b
  rw [LinearMap.trace_eq_matrix_trace ℂ bt, Matrix.trace]
  simp_rw [LinearMap.trace_eq_matrix_trace ℂ (b _), Matrix.trace]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (bt.repr (PiTensorProduct.map f (bt idx))) idx =
    ∏ i : ι, (LinearMap.toMatrix (b i) (b i) (f i)) (idx i) (idx i)
  rw [_root_.Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
  rw [_root_.Basis.piTensorProduct_repr_tprod_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply]

/-- **Parabolic induction product formula** (`paper.tex`, Lemma 4):
for any `π : SetPart r` with block sizes `∑_{B ∈ π} m B = n`, the Frobenius characteristic of the
induced `S_n`-representation `Ind(⊠_{B ∈ π} V_B)` equals `∏_{B ∈ π} Frob(V_B)`. -/
theorem frobRep_indBoxProdRep {r n : ℕ} (π : SetPart r) (m : Finset (Fin r) → ℕ)
    (hm : ∑ B ∈ π.parts, m B = n)
    (V : π.parts → Type)
    [∀ B, AddCommGroup (V B)] [∀ B, Module ℂ (V B)] [∀ B, Module.Finite ℂ (V B)]
    (ρ : ∀ B : π.parts, Representation ℂ (Equiv.Perm (Fin (m B.1))) (V B))
    (eL : ∀ (L : LabelAlloc π m n) (B : π.parts), Fin (m B.1) ≃ L.1 B) :
    frobRep (indBoxProdRep π m V ρ eL) = ∏ B : π.parts, frobRep (ρ B) := by
  let W := ⨂[ℂ] B : π.parts, V B
  have hmem_inv : ∀ (g : Equiv.Perm (Fin n)) (L : LabelAlloc π m n)
      (hfix : actLabelAlloc g⁻¹ L = L) (B : π.parts) (y : L.1 B),
      g⁻¹ y.1 ∈ L.1 B := fun g L hfix B y => by
    let x := y.1
    have hx : x ∈ L.1 B := y.2
    have h1 : (actLabelAlloc g⁻¹ L).1 B = L.1 B := congrFun (congrArg Subtype.val hfix) B
    change g⁻¹ x ∈ L.1 B
    rw [← h1]
    exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  have htr : ∀ g : Equiv.Perm (Fin n),
      (indBoxProdRep π m V ρ eL).character g =
      ∑ L : LabelAlloc π m n,
        if hfix : actLabelAlloc g⁻¹ L = L then
          ∏ B : π.parts, (ρ B).character
            ((eL L B).trans
              ({ toFun := fun x => ⟨g x.1, by
                   have := congrFun (congrArg Subtype.val hfix) B
                   have hx : x.1 ∈ (actLabelAlloc g⁻¹ L).1 B := this.symm ▸ x.2
                   obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
                   have : g x.1 = a := by rw [← hag]; simp
                   rwa [this]⟩
                 invFun := fun y => ⟨g⁻¹ y.1, hmem_inv g L hfix B y⟩
                 left_inv := fun x => Subtype.ext (by simp)
                 right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
            |>.trans (eL L B).symm)
        else 0 := by
    intro g
    let bW := Module.Basis.ofVectorSpace ℂ W
    have : Finite (Module.Basis.ofVectorSpaceIndex ℂ W) := Module.Finite.finite_basis bW
    let _ := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex ℂ W)
    change LinearMap.trace ℂ (LabelAlloc π m n → W) (indBoxProdRep π m V ρ eL g) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis (fun _ : LabelAlloc π m n => bW)), Matrix.trace]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun L _ => ?_
    by_cases hfix : actLabelAlloc g⁻¹ L = L
    · rw [dite_eq_left hfix]
      let hB : ∀ B : π.parts, Equiv.Perm (Fin (m B.1)) := fun B =>
        (eL L B).trans
          ({ toFun := fun x => ⟨g x.1, by
               have := congrFun (congrArg Subtype.val hfix) B
               have hx : x.1 ∈ (actLabelAlloc g⁻¹ L).1 B := this.symm ▸ x.2
               obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
               have : g x.1 = a := by rw [← hag]; simp
               rwa [this]⟩
             invFun := fun y => ⟨g⁻¹ y.1, hmem_inv g L hfix B y⟩
             left_inv := fun x => Subtype.ext (by simp)
             right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
        |>.trans (eL L B).symm
      have hdiag : ∀ i,
          (LinearMap.toMatrix (Pi.basis (fun _ : LabelAlloc π m n => bW))
            (Pi.basis (fun _ : LabelAlloc π m n => bW)) (indBoxProdRep π m V ρ eL g)) ⟨L, i⟩ ⟨L, i⟩ =
          (LinearMap.toMatrix bW bW (PiTensorProduct.map (fun B => ρ B (hB B)))) i i := by
        intro i
        rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
        simp only [Pi.basis_repr, Pi.basis_apply]
        change bW.repr ((indBoxProdRep π m V ρ eL g (Pi.single L (bW i))) L) i = _
        dsimp only [indBoxProdRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have htrL : ∀ (M₁ M₂ : LabelAlloc π m n), M₁ = M₂ →
            (PiTensorProduct.map (fun B => ρ B
              (((eL M₁ B).trans
                ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
                   invFun := fun y => ⟨g⁻¹ y.1, by
                     obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
                     have : g⁻¹ y.1 = a := by rw [← hay]; simp
                     rwa [this]⟩
                   left_inv := fun x => Subtype.ext (by simp)
                   right_inv := fun y => Subtype.ext (by simp) } : M₁.1 B ≃ (actLabelAlloc g M₁).1 B)).trans
                (eL (actLabelAlloc g M₁) B).symm))) ((Pi.single L (bW i) : LabelAlloc π m n → W) M₁) =
            (PiTensorProduct.map (fun B => ρ B
              (((eL M₂ B).trans
                ({ toFun := fun x => ⟨g x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
                   invFun := fun y => ⟨g⁻¹ y.1, by
                     obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
                     have : g⁻¹ y.1 = a := by rw [← hay]; simp
                     rwa [this]⟩
                   left_inv := fun x => Subtype.ext (by simp)
                   right_inv := fun y => Subtype.ext (by simp) } : M₂.1 B ≃ (actLabelAlloc g M₂).1 B)).trans
                (eL (actLabelAlloc g M₂) B).symm))) ((Pi.single L (bW i) : LabelAlloc π m n → W) M₂) := by
          rintro M₁ _ rfl; rfl
        rw [htrL _ _ hfix, Pi.single_eq_same]
        congr 2
        apply LinearMap.congr_fun
        apply congrArg PiTensorProduct.map
        funext B; congr 1
        ext k
        have hact1 : actLabelAlloc g L = L := by
          have := congrArg (actLabelAlloc g) hfix
          have hcomp : actLabelAlloc g (actLabelAlloc g⁻¹ L) = L := by
            apply Subtype.ext; funext B'; ext x
            simp [Equiv.Perm.inv_def]
          exact (hcomp.symm.trans this).symm
        have hsub : ∀ (M₁ M₂ : LabelAlloc π m n) (hM : M₁ = M₂) (y : Fin n) (h₁ : y ∈ M₁.1 B) (h₂ : y ∈ M₂.1 B),
            (eL M₁ B).symm ⟨y, h₁⟩ = (eL M₂ B).symm ⟨y, h₂⟩ := by
          rintro M₁ _ rfl _ _ _; rfl
        exact congrArg Fin.val (hsub (actLabelAlloc g L) L hact1 _ _ _)
      simp_rw [Matrix.diag_apply, hdiag]
      change Matrix.trace (LinearMap.toMatrix bW bW (PiTensorProduct.map (fun B => ρ B (hB B)))) = _
      rw [← LinearMap.trace_eq_matrix_trace ℂ bW, trace_piTensorProduct_map]
      rfl
    · rw [dite_eq_right hfix]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      simp only [Pi.basis_repr, Pi.basis_apply]
      change bW.repr ((indBoxProdRep π m V ρ eL g (Pi.single L (bW i))) L) i = 0
      dsimp only [indBoxProdRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      have hzero : (Pi.single L (bW i) : LabelAlloc π m n → W) (actLabelAlloc g⁻¹ L) = 0 := by
        simp [hfix]
      rw [hzero, map_zero, map_zero, Finsupp.zero_apply]
  unfold frobRep frobChar
  simp_rw [htr]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  have hL_sum : ∀ L : LabelAlloc π m n,
      ∑ g : Equiv.Perm (Fin n),
        (if hfix : actLabelAlloc g⁻¹ L = L then
          ∏ B : π.parts, (ρ B).character
            ((eL L B).trans
              ({ toFun := fun x => ⟨g x.1, by
                   have := congrFun (congrArg Subtype.val hfix) B
                   have hx : x.1 ∈ (actLabelAlloc g⁻¹ L).1 B := this.symm ▸ x.2
                   obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
                   have : g x.1 = a := by rw [← hag]; simp
                   rwa [this]⟩
                 invFun := fun y => ⟨g⁻¹ y.1, hmem_inv g L hfix B y⟩
                 left_inv := fun x => Subtype.ext (by simp)
                 right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
            |>.trans (eL L B).symm)
        else 0) • pPerm (K := ℂ) g =
      ∏ B : π.parts, ∑ hB : Equiv.Perm (Fin (m B.1)), (ρ B).character hB • pPerm (K := ℂ) hB := by
    intro L
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun g : Equiv.Perm (Fin n) => actLabelAlloc g⁻¹ L = L)]
    have hnot : ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => ¬ actLabelAlloc g⁻¹ L = L),
        (if hfix : actLabelAlloc g⁻¹ L = L then
          ∏ B : π.parts, (ρ B).character
            ((eL L B).trans
              ({ toFun := fun x => ⟨g x.1, by
                   have := congrFun (congrArg Subtype.val hfix) B
                   have hx : x.1 ∈ (actLabelAlloc g⁻¹ L).1 B := this.symm ▸ x.2
                   obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
                   have : g x.1 = a := by rw [← hag]; simp
                   rwa [this]⟩
                 invFun := fun y => ⟨g⁻¹ y.1, hmem_inv g L hfix B y⟩
                 left_inv := fun x => Subtype.ext (by simp)
                 right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
            |>.trans (eL L B).symm)
        else 0) • pPerm (K := ℂ) g = 0 :=
      Finset.sum_eq_zero fun g hg => by rw [dite_eq_right (Finset.mem_filter.mp hg).2, zero_smul]
    rw [hnot, add_zero]
    let Fg : Equiv.Perm (Fin n) → SymmFunc ℂ := fun g =>
      (if hfix : actLabelAlloc g⁻¹ L = L then
        ∏ B : π.parts, (ρ B).character
          ((eL L B).trans
            ({ toFun := fun x => ⟨g x.1, by
                 have := congrFun (congrArg Subtype.val hfix) B
                 have hx : x.1 ∈ (actLabelAlloc g⁻¹ L).1 B := this.symm ▸ x.2
                 obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
                 have : g x.1 = a := by rw [← hag]; simp
                 rwa [this]⟩
               invFun := fun y => ⟨g⁻¹ y.1, hmem_inv g L hfix B y⟩
               left_inv := fun x => Subtype.ext (by simp)
               right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
          |>.trans (eL L B).symm)
      else 0) • pPerm (K := ℂ) g
    have hsub_sum :
        ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => actLabelAlloc g⁻¹ L = L), Fg g =
        ∑ g : {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L}, Fg g.1 := by
      exact (Finset.sum_subtype (Finset.univ.filter (fun g => actLabelAlloc g⁻¹ L = L))
        (p := fun g => actLabelAlloc g⁻¹ L = L) (fun _ => by simp) Fg)
    change ∑ g ∈ Finset.univ.filter (fun g : Equiv.Perm (Fin n) => actLabelAlloc g⁻¹ L = L), Fg g = _
    rw [hsub_sum]
    have hfilt : ∑ g : {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L}, Fg g.1 =
      ∑ g : {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L},
        (∏ B : π.parts, (ρ B).character
          ((eL L B).trans
            ({ toFun := fun x => ⟨g.1 x.1, by
                 have := congrFun (congrArg Subtype.val g.2) B
                 have hx : x.1 ∈ (actLabelAlloc g.1⁻¹ L).1 B := this.symm ▸ x.2
                 obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
                 have : g.1 x.1 = a := by rw [← hag]; simp
                 rwa [this]⟩
               invFun := fun y => ⟨g.1⁻¹ y.1, hmem_inv g.1 L g.2 B y⟩
               left_inv := fun x => Subtype.ext (by simp)
               right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
          |>.trans (eL L B).symm)) • pPerm (K := ℂ) g.1 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      dsimp only [Fg]
      rw [dite_eq_left g.2]
    rw [hfilt]
    -- Biject `{g // actLabelAlloc g⁻¹ L = L}` with `∀ B : π.parts, Perm (Fin (m B.1))`!
    have hdisjL : (π.parts : Set (Finset (Fin r))).PairwiseDisjoint
        (fun B => if h : B ∈ π.parts then L.1 ⟨B, h⟩ else ∅) := by
      intro A hA B hB hAB
      have hA' : A ∈ π.parts := hA
      have hB' : B ∈ π.parts := hB
      change Disjoint (if h : A ∈ π.parts then L.1 ⟨A, h⟩ else ∅)
        (if h : B ∈ π.parts then L.1 ⟨B, h⟩ else ∅)
      rw [dite_eq_left hA', dite_eq_left hB']
      exact L.2.2.1 ⟨A, hA'⟩ ⟨B, hB'⟩ (fun h => hAB (congrArg Subtype.val h))
    have hcoverL : π.parts.biUnion (fun B => if h : B ∈ π.parts then L.1 ⟨B, h⟩ else ∅) =
        Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      have hx : x ∈ Finset.univ.biUnion L.1 := by rw [L.2.2.2]; exact Finset.mem_univ x
      obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hx
      exact ⟨B.1, B.2, by simpa [B.2] using hB⟩
    have hsetL : ∀ B : π.parts,
        (L.1 B : Set (Fin n)) = ((if hb : B.1 ∈ π.parts then L.1 ⟨B.1, hb⟩ else ∅ : Finset (Fin n)) : Set (Fin n)) :=
      fun B => by simp [B.2]
    let emb : (∀ B : π.parts, Equiv.Perm (Fin (m B.1))) → Equiv.Perm (Fin n) := fun h =>
      blockPermEmbed π.parts (fun B => if hb : B ∈ π.parts then L.1 ⟨B, hb⟩ else ∅)
        hdisjL hcoverL m (fun B hb => (eL L ⟨B, hb⟩).trans (Set.equivOfEq (hsetL ⟨B, hb⟩)))
        (fun B hb => h ⟨B, hb⟩)
    have hemb_apply : ∀ (h : ∀ B : π.parts, Equiv.Perm (Fin (m B.1))) (B : π.parts) (x : L.1 B),
        emb h x.1 = (eL L B (h B ((eL L B).symm x))).1 := by
      intro h B x
      -- In `noncommProd`, all other factors fix `x.1` since `x.1 ∈ L B` and blocks are disjoint!
      unfold emb blockPermEmbed
      have hBmem : B ∈ π.parts.attach := Finset.mem_attach _ _
      have hcomm : (π.parts.attach : Set π.parts).Pairwise fun a b =>
          Commute ((h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a))))
            ((h b).extendDomain ((eL L b).trans (Set.equivOfEq (hsetL b)))) := by
        intro a _ b _ hab
        have hd : Equiv.Perm.Disjoint
            ((h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a))))
            ((h b).extendDomain ((eL L b).trans (Set.equivOfEq (hsetL b)))) := by
          intro y
          by_cases hya : y ∈ L.1 a
          · right
            have hyb : y ∉ (if hb : b.1 ∈ π.parts then L.1 ⟨b.1, hb⟩ else ∅) := by
              rw [dite_eq_left b.2]; exact Finset.disjoint_left.mp (L.2.2.1 a b hab) hya
            exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hyb
          · left
            have hya' : y ∉ (if ha : a.1 ∈ π.parts then L.1 ⟨a.1, ha⟩ else ∅) := by
              rw [dite_eq_left a.2]; exact hya
            exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hya'
        exact hd.commute
      have hnoncomm_fix : ∀ (t : Finset π.parts)
          (ht : (t : Set π.parts).Pairwise fun a b =>
            Commute ((h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a))))
              ((h b).extendDomain ((eL L b).trans (Set.equivOfEq (hsetL b))))),
          B ∉ t →
          (t.noncommProd (fun a => (h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a)))) ht) x.1 = x.1 := by
        intro t ht hBt
        induction t using Finset.induction_on with
        | empty => rw [Finset.noncommProd_empty]; rfl
        | insert a t hat ih =>
          rw [Finset.noncommProd_insert_of_notMem t a _ _ hat, Equiv.Perm.mul_apply]
          have hne : a ≠ B := fun h => hBt (h ▸ Finset.mem_insert_self a t)
          have hBt' : B ∉ t := fun h => hBt (Finset.mem_insert_of_mem h)
          rw [ih _ hBt']
          have hxnot : x.1 ∉ (if ha : a.1 ∈ π.parts then L.1 ⟨a.1, ha⟩ else ∅) := by
            rw [dite_eq_left a.2]
            exact Finset.disjoint_left.mp (L.2.2.1 B a hne.symm) x.2
          exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxnot
      have hcomm_erase : ((π.parts.attach.erase B : Finset π.parts) : Set π.parts).Pairwise fun a b =>
          Commute ((h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a))))
            ((h b).extendDomain ((eL L b).trans (Set.equivOfEq (hsetL b)))) :=
        hcomm.mono (by simp)
      have hfix_erase : ((π.parts.attach.erase B).noncommProd
          (fun a => (h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a)))) hcomm_erase) x.1 = x.1 :=
        hnoncomm_fix (π.parts.attach.erase B) hcomm_erase (Finset.notMem_erase B _)
      have herase : π.parts.attach.noncommProd
          (fun a => (h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a)))) hcomm =
          (h B).extendDomain ((eL L B).trans (Set.equivOfEq (hsetL B))) *
          (π.parts.attach.erase B).noncommProd
            (fun a => (h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a)))) hcomm_erase :=
        (Finset.mul_noncommProd_erase π.parts.attach hBmem
          (fun a => (h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a))))
          hcomm).symm
      change ((π.parts.attach.noncommProd
        (fun a => (h a).extendDomain ((eL L a).trans (Set.equivOfEq (hsetL a)))) hcomm) x.1) = _
      rw [herase, Equiv.Perm.mul_apply, hfix_erase]
      have hxsub : x.1 ∈ (if hB : B.1 ∈ π.parts then L.1 ⟨B.1, hB⟩ else ∅) := by
        rw [dite_eq_left B.2]; exact x.2
      have h1 := Equiv.Perm.extendDomain_apply_subtype (h B)
        ((eL L B).trans (Set.equivOfEq (hsetL B))) hxsub
      rw [h1]
      rfl
    let invFix : {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L} →
        ∀ B : π.parts, Equiv.Perm (Fin (m B.1)) := fun g B =>
      (eL L B).trans
        ({ toFun := fun x => ⟨g.1 x.1, by
             have := congrFun (congrArg Subtype.val g.2) B
             have hx : x.1 ∈ (actLabelAlloc g.1⁻¹ L).1 B := this.symm ▸ x.2
             obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hx
             have : g.1 x.1 = a := by rw [← hag]; simp
             rwa [this]⟩
           invFun := fun y => ⟨g.1⁻¹ y.1, hmem_inv g.1 L g.2 B y⟩
           left_inv := fun x => Subtype.ext (by simp)
           right_inv := fun y => Subtype.ext (by simp) } : L.1 B ≃ L.1 B)
      |>.trans (eL L B).symm
    let equivFix : (∀ B : π.parts, Equiv.Perm (Fin (m B.1))) ≃
        {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L} :=
      { toFun := fun h => ⟨emb h, by
          apply Subtype.ext; funext B; ext y
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨a, ha, rfl⟩
            let z := eL L B ((h B)⁻¹ ((eL L B).symm ⟨a, ha⟩))
            have hz_emb : emb h z.1 = a := by
              rw [hemb_apply h B z]
              simp [z]
            have hz_inv : (emb h)⁻¹ a = z.1 := by
              rw [← hz_emb, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
            rw [hz_inv]; exact z.2
          · intro hy
            refine ⟨emb h y, ?_, by simp⟩
            rw [hemb_apply h B ⟨y, hy⟩]; exact (eL L B _).2⟩
        invFun := invFix
        left_inv := fun h => by
          funext B; refine Equiv.ext fun i => ?_
          dsimp only [invFix, Equiv.trans_apply, Equiv.coe_fn_mk]
          have h1 : emb h (eL L B i).1 = (eL L B (h B i)).1 := by
            simpa using hemb_apply h B (eL L B i)
          have hsub_eq : ∀ (y : Fin n) (hy : y ∈ L.1 B), y = (eL L B (h B i)).1 →
              (⟨y, hy⟩ : L.1 B) = eL L B (h B i) := fun _ _ h => Subtype.ext h
          rw [hsub_eq _ _ h1, Equiv.symm_apply_apply]
        right_inv := fun g => Subtype.ext (Equiv.ext fun x => by
          have hx : x ∈ Finset.univ.biUnion L.1 := by rw [L.2.2.2]; exact Finset.mem_univ x
          obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hx
          change emb (invFix g) x = g.1 x
          rw [hemb_apply (invFix g) B ⟨x, hB⟩]
          simp [invFix]) }
    have hsum_eq :
        ∑ g : {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L},
          (∏ B : π.parts, (ρ B).character (invFix g B)) • pPerm (K := ℂ) g.1 =
        ∑ h : ∀ B : π.parts, Equiv.Perm (Fin (m B.1)),
          (∏ B : π.parts, (ρ B).character (h B)) • ∏ B : π.parts, pPerm (K := ℂ) (h B) := by
      symm
      refine Fintype.sum_equiv equivFix _ _ fun h => ?_
      have hterm : ∀ B : π.parts, invFix (equivFix h) B = h B :=
        fun B => congrFun (equivFix.left_inv h) B
      simp_rw [hterm]
      congr 1
      have hp := pPerm_blockPermEmbed (K := ℂ) π.parts
        (fun B => if hb : B ∈ π.parts then L.1 ⟨B, hb⟩ else ∅)
        hdisjL hcoverL m (fun B hb => (eL L ⟨B, hb⟩).trans (Set.equivOfEq (hsetL ⟨B, hb⟩)))
        (fun B hb => h ⟨B, hb⟩)
      exact hp.symm
    change ∑ g : {g : Equiv.Perm (Fin n) // actLabelAlloc g⁻¹ L = L},
        (∏ B : π.parts, (ρ B).character (invFix g B)) • pPerm (K := ℂ) g.1 = _
    rw [hsum_eq]
    -- Factor `∑ h : Π B, Perm (Fin (m B)), (∏ B, c_B(h B)) • (∏ B, p(h B)) = ∏ B, ∑ hB, c_B(hB) • p(hB)`!
    have hsmul_prod : ∀ h : ∀ B : π.parts, Equiv.Perm (Fin (m B.1)),
        (∏ B : π.parts, (ρ B).character (h B)) • (∏ B : π.parts, pPerm (K := ℂ) (h B)) =
        ∏ B : π.parts, ((ρ B).character (h B) • pPerm (K := ℂ) (h B)) := fun h => by
      simp_rw [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]
    simp_rw [hsmul_prod]
    exact (Fintype.prod_sum (fun (B : π.parts) (hB : Equiv.Perm (Fin (m B.1))) =>
      (ρ B).character hB • pPerm (K := ℂ) hB)).symm
  -- Step 3: Sum the constant `hL_sum L` over all `L : LabelAlloc π m n` and cancel factorials!
  simp_rw [hL_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Count `Fintype.card (LabelAlloc π m n) * ∏ B, (m B)! = n!` via explicit bijection!
  have hcard_alloc : Fintype.card (LabelAlloc π m n) * ∏ B : π.parts, (m B.1).factorial = n.factorial := by
    -- Construct a reference allocation `L₀` from `(Σ B : π.parts, Fin (m B.1)) ≃ Fin n`.
    let eSig : (Σ B : π.parts, Fin (m B.1)) ≃ Fin n :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        rw [Finset.sum_coe_sort π.parts m, hm])
    let L₀ : LabelAlloc π m n :=
      ⟨fun B => Finset.univ.image (fun i : Fin (m B.1) => eSig ⟨B, i⟩),
       fun B => by
         rw [Finset.card_image_of_injective _ (fun a b h => by
           have := eSig.injective h; exact eq_of_heq (Sigma.mk.inj this).2),
           Finset.card_univ, Fintype.card_fin],
       fun B₁ B₂ hne => by
         rw [Finset.disjoint_left]
         intro x h1 h2
         obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
         obtain ⟨b, _, hba⟩ := Finset.mem_image.mp h2
         exact hne (Sigma.mk.inj (eSig.injective hba)).1.symm,
       by
         ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, iff_true]
         exact ⟨(eSig.symm x).1, (eSig.symm x).2, by simp⟩⟩
    let mkPerm : LabelAlloc π m n → (∀ B : π.parts, Equiv.Perm (Fin (m B.1))) → Equiv.Perm (Fin n) :=
      fun L h =>
        let fwd : (Σ B : π.parts, Fin (m B.1)) → Fin n := fun ⟨B, i⟩ => (eL L B (h B i)).1
        have hfwd_inj : Function.Injective fwd := by
          rintro ⟨B₁, i₁⟩ ⟨B₂, i₂⟩ heq
          dsimp only [fwd] at heq
          have hB : B₁ = B₂ := by
            by_contra hne
            exact Finset.disjoint_left.mp (L.2.2.1 B₁ B₂ hne) (eL L B₁ _).2 (heq ▸ (eL L B₂ _).2)
          subst hB
          have hi : i₁ = i₂ := (h B₁).injective ((eL L B₁).injective (Subtype.ext heq))
          subst hi; rfl
        have hfwd_bij : Function.Bijective fwd :=
          (Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, Fintype.card_congr eSig⟩
        eSig.symm.trans (Equiv.ofBijective fwd hfwd_bij)
    have hmkPerm_apply : ∀ L h (B : π.parts) (i : Fin (m B.1)),
        mkPerm L h (eSig ⟨B, i⟩) = (eL L B (h B i)).1 := fun L h B i => by
      simp [mkPerm]
    let hOf : Equiv.Perm (Fin n) → ∀ B : π.parts, Equiv.Perm (Fin (m B.1)) := fun g B =>
      ({ toFun := fun i => ⟨g (eSig ⟨B, i⟩),
           Finset.mem_map.mpr ⟨eSig ⟨B, i⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩⟩
         invFun := fun y =>
           let z := g⁻¹ y.1
           have hz : z ∈ L₀.1 B := by
             obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
             have : z = a := by simp [z, ← hay]
             rwa [this]
           Classical.choose (Finset.mem_image.mp hz)
         left_inv := fun i => by
           dsimp only
           have hgg : g⁻¹ (g (eSig ⟨B, i⟩)) = eSig ⟨B, i⟩ := by
             rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
           have hz : g⁻¹ (g (eSig ⟨B, i⟩)) ∈ L₀.1 B := by
             rw [hgg]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
           have hspec := (Classical.choose_spec (Finset.mem_image.mp hz)).2
           exact eq_of_heq (Sigma.mk.inj (eSig.injective (hspec.trans hgg))).2
         right_inv := fun y => by
           apply Subtype.ext; dsimp only
           have hz : g⁻¹ y.1 ∈ L₀.1 B := by
             obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
             have : g⁻¹ y.1 = a := by rw [← hay]; simp
             rwa [this]
           have hspec := (Classical.choose_spec (Finset.mem_image.mp hz)).2
           rw [hspec, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] } :
             Fin (m B.1) ≃ (actLabelAlloc g L₀).1 B).trans (eL (actLabelAlloc g L₀) B).symm
    let bij : (LabelAlloc π m n × (∀ B : π.parts, Equiv.Perm (Fin (m B.1)))) ≃ Equiv.Perm (Fin n) :=
      { toFun := fun ⟨L, h⟩ => mkPerm L h
        invFun := fun g => (actLabelAlloc g L₀, hOf g)
        left_inv := fun ⟨L, h⟩ => by
          have hL : actLabelAlloc (mkPerm L h) L₀ = L := by
            apply Subtype.ext; funext B; ext x
            simp only [L₀, Finset.mem_map, Finset.mem_image, Finset.mem_univ,
              true_and, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
              rw [hmkPerm_apply]; exact (eL L B (h B i)).2
            · intro hx
              refine ⟨eSig ⟨B, (h B)⁻¹ ((eL L B).symm ⟨x, hx⟩)⟩, ⟨_, rfl⟩, ?_⟩
              rw [hmkPerm_apply]; simp
          refine Prod.ext hL ?_
          funext B; refine Equiv.ext fun i => ?_
          have hsub : ∀ (M₁ M₂ : LabelAlloc π m n) (hM : M₁ = M₂) (y : Fin n)
              (h₁ : y ∈ M₁.1 B) (h₂ : y ∈ M₂.1 B),
              (eL M₁ B).symm ⟨y, h₁⟩ = (eL M₂ B).symm ⟨y, h₂⟩ := by
            rintro M₁ _ rfl _ _ _; rfl
          dsimp only [hOf, Equiv.trans_apply, Equiv.coe_fn_mk]
          have h2 : (⟨mkPerm L h (eSig ⟨B, i⟩),
              Finset.mem_map.mpr ⟨eSig ⟨B, i⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩⟩ :
              (actLabelAlloc (mkPerm L h) L₀).1 B) =
              ⟨(eL L B (h B i)).1, by rw [hL]; exact (eL L B (h B i)).2⟩ :=
            Subtype.ext (hmkPerm_apply L h B i)
          have h3 := congrArg (eL (actLabelAlloc (mkPerm L h) L₀) B).symm h2
          rw [h3, hsub _ L hL _ _ (eL L B (h B i)).2, Equiv.symm_apply_apply]
        right_inv := fun g => Equiv.ext fun x => by
          have hx : x = eSig ⟨(eSig.symm x).1, (eSig.symm x).2⟩ := by simp
          calc
            mkPerm (actLabelAlloc g L₀) (hOf g) x
                = mkPerm (actLabelAlloc g L₀) (hOf g) (eSig ⟨(eSig.symm x).1, (eSig.symm x).2⟩) :=
                  congrArg _ hx
            _ = (eL (actLabelAlloc g L₀) (eSig.symm x).1 (hOf g (eSig.symm x).1 (eSig.symm x).2)).1 :=
                  hmkPerm_apply (actLabelAlloc g L₀) (hOf g) (eSig.symm x).1 (eSig.symm x).2
            _ = g (eSig ⟨(eSig.symm x).1, (eSig.symm x).2⟩) := by
                  simp [hOf]
            _ = g x := congrArg g hx.symm }
    have hcard := Fintype.card_congr bij
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin] at hcard
    simp only [Fintype.card_perm, Fintype.card_fin] at hcard
    exact hcard
  have hscalar : (n.factorial : ℂ)⁻¹ * (Fintype.card (LabelAlloc π m n) : ℂ) =
      ∏ B : π.parts, ((m B.1).factorial : ℂ)⁻¹ := by
    have hprod_ne : (∏ B : π.parts, ((m B.1).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun B _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinv_prod : (∏ B : π.parts, ((m B.1).factorial : ℂ)⁻¹) =
        (∏ B : π.parts, ((m B.1).factorial : ℂ))⁻¹ := Finset.prod_inv_distrib _
    rw [hinv_prod]
    have hcast : (Fintype.card (LabelAlloc π m n) : ℂ) * ∏ B : π.parts, ((m B.1).factorial : ℂ) =
        (n.factorial : ℂ) := by exact_mod_cast hcard_alloc
    apply mul_left_cancel₀ hn_ne
    apply mul_right_cancel₀ hprod_ne
    calc
      (n.factorial : ℂ) * ((n.factorial : ℂ)⁻¹ * (Fintype.card (LabelAlloc π m n) : ℂ)) *
          ∏ B : π.parts, ((m B.1).factorial : ℂ)
          = ((n.factorial : ℂ) * (n.factorial : ℂ)⁻¹) *
              ((Fintype.card (LabelAlloc π m n) : ℂ) * ∏ B : π.parts, ((m B.1).factorial : ℂ)) := by ring
      _ = (n.factorial : ℂ) := by rw [mul_inv_cancel₀ hn_ne, one_mul, hcast]
      _ = (n.factorial : ℂ) * ((∏ B : π.parts, ((m B.1).factorial : ℂ))⁻¹ *
            ∏ B : π.parts, ((m B.1).factorial : ℂ)) := by rw [inv_mul_cancel₀ hprod_ne, mul_one]
      _ = (n.factorial : ℂ) * (∏ B : π.parts, ((m B.1).factorial : ℂ))⁻¹ *
            ∏ B : π.parts, ((m B.1).factorial : ℂ) := by ring
  have hsmul_eq : (n.factorial : ℂ)⁻¹ •
      ((Fintype.card (LabelAlloc π m n) : ℂ) •
        ∏ B : π.parts, ∑ hB : Equiv.Perm (Fin (m B.1)), (ρ B).character hB • pPerm (K := ℂ) hB) =
      (∏ B : π.parts, ((m B.1).factorial : ℂ)⁻¹) •
        ∏ B : π.parts, ∑ hB : Equiv.Perm (Fin (m B.1)), (ρ B).character hB • pPerm (K := ℂ) hB := by
    rw [smul_smul, hscalar]
  have hcast_smul : ((Fintype.card (LabelAlloc π m n) : ℕ) : SymmFunc ℂ) *
      ∏ B : π.parts, ∑ hB : Equiv.Perm (Fin (m B.1)), (ρ B).character hB • pPerm (K := ℂ) hB =
      (Fintype.card (LabelAlloc π m n) : ℂ) •
        ∏ B : π.parts, ∑ hB : Equiv.Perm (Fin (m B.1)), (ρ B).character hB • pPerm (K := ℂ) hB := by
    rw [Algebra.smul_def]; simp
  rw [hcast_smul, hsmul_eq]
  simp_rw [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

end Dolega
