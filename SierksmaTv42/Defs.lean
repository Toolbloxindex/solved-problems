module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Core Definitions, Compactness Limits, and Polynomial Density

This module defines unordered `r`-part Tverberg partitions of labelled point
configurations in `ℝ^d`, the Tverberg count `tverbergCount` and minimum `Tv r d`,
and proves two foundational tools used in both Theorem 1 and Theorem 2:

1. **Compactness limits**: For any fixed partition `P`, the locus of point
   configurations admitting `P` as a Tverberg partition is closed, so any
   lower bound on `tverbergCount` over a dense subset extends to all
   configurations. Likewise, the locus of arrays with `0` in their convex hull
   is closed.
2. **Multivariate polynomial density**: The nonvanishing locus of any nonzero
   real multivariate polynomial is open and dense.
-/

@[expose] public section

namespace SierksmaTv42

open scoped Topology BigOperators

/-- An unordered partition of `Fin N` into `r` nonempty pairwise-disjoint parts. -/
def IsPartitionInto {N : ℕ} (r : ℕ) (P : Finset (Finset (Fin N))) : Prop :=
  P.card = r ∧
  (∀ S ∈ P, S.Nonempty) ∧
  (P : Set (Finset (Fin N))).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ

/-- `P` is an unordered `r`-part Tverberg partition of a labelled configuration
`a : Fin N → (Fin d → ℝ)`. -/
def IsTverbergPartition {d N : ℕ} (r : ℕ) (a : Fin N → (Fin d → ℝ))
    (P : Finset (Finset (Fin N))) : Prop :=
  IsPartitionInto r P ∧
  ∃ q : Fin d → ℝ, ∀ S ∈ P, q ∈ convexHull ℝ (a '' (S : Set (Fin N)))

/-- The finite set of all unordered `r`-part Tverberg partitions of `a`. -/
noncomputable def tverbergPartitions {d N : ℕ} (r : ℕ) (a : Fin N → (Fin d → ℝ)) :
    Finset (Finset (Finset (Fin N))) := by
  classical
  exact Finset.univ.filter (fun P => IsTverbergPartition r a P)

/-- The number `T` of unordered `r`-part Tverberg partitions of `a`. -/
noncomputable def tverbergCount {d N : ℕ} (r : ℕ) (a : Fin N → (Fin d → ℝ)) : ℕ :=
  (tverbergPartitions r a).card

/-- `Tv_r(d)`: minimum of `tverbergCount r a` over all configurations of
`(r - 1) * (d + 1) + 1` labelled points in `ℝ^d`. -/
noncomputable def Tv (r d : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ a : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), tverbergCount r a = k }

theorem mem_tverbergPartitions_iff {d N : ℕ} {r : ℕ} {a : Fin N → (Fin d → ℝ)}
    {P : Finset (Finset (Fin N))} :
    P ∈ tverbergPartitions r a ↔ IsTverbergPartition r a P := by
  classical
  simp [tverbergPartitions]

theorem Tv_le_tverbergCount {r d : ℕ}
    (a : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) :
    Tv r d ≤ tverbergCount r a :=
  Nat.sInf_le ⟨a, rfl⟩

theorem le_Tv_of_forall {r d k : ℕ}
    (h : ∀ a : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), k ≤ tverbergCount r a) :
    k ≤ Tv r d := by
  refine le_csInf ⟨tverbergCount r (fun _ _ => 0), fun _ _ => 0, rfl⟩ ?_
  rintro _ ⟨a, rfl⟩
  exact h a

theorem Tv_eq_of_bounds {r d k : ℕ}
    (hlow : ∀ a : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), k ≤ tverbergCount r a)
    (hup : ∃ a : Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ), tverbergCount r a = k) :
    Tv r d = k := by
  apply le_antisymm
  · rcases hup with ⟨a, ha⟩
    rw [← ha]
    exact Tv_le_tverbergCount a
  · exact le_Tv_of_forall hlow

/-! ### Convex hull characterization via finite convex weights -/

theorem mem_convexHull_image_iff_exists_weights {ι E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (f : ι → E) (q : E) :
    q ∈ convexHull ℝ (f '' (S : Set ι)) ↔
      ∃ w : ι → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i = 1) ∧ ∑ i ∈ S, w i • f i = q := by
  classical
  constructor
  · intro hq
    rw [← Finset.coe_image, Finset.convexHull_eq] at hq
    rcases hq with ⟨v, hv_nonneg, hv_sum, hcenter⟩
    have hchoose : ∀ y ∈ S.image f, ∃ i ∈ S, f i = y := fun y hy => Finset.mem_image.mp hy
    choose pre hpre_mem hpre_eq using hchoose
    refine ⟨fun i => ∑ y ∈ S.image f, if h : y ∈ S.image f then
        if pre y h = i then v y else 0 else 0, ?_, ?_, ?_⟩
    · intro i _
      refine Finset.sum_nonneg fun y hy => ?_
      simp only [hy, ↓reduceDIte]
      split_ifs
      · exact hv_nonneg y hy
      · exact le_rfl
    · rw [Finset.sum_comm]
      calc
        ∑ y ∈ S.image f, ∑ i ∈ S,
            (if h : y ∈ S.image f then if pre y h = i then v y else 0 else 0)
          = ∑ y ∈ S.image f, v y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            simp only [hy, ↓reduceDIte]
            rw [Finset.sum_ite_eq S (pre y hy) (fun _ => v y)]
            simp [hpre_mem y hy]
        _ = 1 := hv_sum
    · calc
        ∑ i ∈ S, (∑ y ∈ S.image f,
            (if h : y ∈ S.image f then if pre y h = i then v y else 0 else 0)) • f i
          = ∑ i ∈ S, ∑ y ∈ S.image f,
              (if h : y ∈ S.image f then if pre y h = i then v y else 0 else 0) • f i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_smul ..
        _ = ∑ y ∈ S.image f, ∑ i ∈ S,
              (if h : y ∈ S.image f then if pre y h = i then v y else 0 else 0) • f i :=
            Finset.sum_comm
        _ = ∑ y ∈ S.image f, v y • y := by
            refine Finset.sum_congr rfl fun y hy => ?_
            simp only [hy, ↓reduceDIte]
            have hite : ∀ i : ι, (if pre y hy = i then v y else 0) • f i =
                if pre y hy = i then v y • f i else 0 := by
              intro i
              split_ifs <;> simp
            simp_rw [hite]
            rw [Finset.sum_ite_eq S (pre y hy) (fun i => v y • f i)]
            simp [hpre_mem y hy, hpre_eq y hy]
        _ = q := by
            simpa [Finset.centerMass, hv_sum] using hcenter
  · rintro ⟨w, hw_nonneg, hw_sum, hlin⟩
    have hmem : S.centerMass w f ∈ convexHull ℝ (f '' (S : Set ι)) :=
      S.centerMass_mem_convexHull hw_nonneg (by rw [hw_sum]; norm_num)
        (fun i hi => Set.mem_image_of_mem f hi)
    simpa [Finset.centerMass, hw_sum, hlin] using hmem

theorem mem_convexHull_range_iff_exists_weights {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (f : ι → E) (q : E) :
    q ∈ convexHull ℝ (Set.range f) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • f i = q := by
  have hrange : Set.range f = f '' (Finset.univ : Finset ι) := by
    ext x
    simp
  rw [hrange, mem_convexHull_image_iff_exists_weights]
  simp

/-! ### Compactness of the standard simplex and closedness of convex-hull loci -/

/-- Continuity of a finite sum of continuous functions into a topological additive monoid. -/
private theorem continuous_finset_sum' {X M ι : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-- The standard probability simplex on a `Finset S`. -/
def stdSimplexOn {ι : Type*} [DecidableEq ι] (S : Finset ι) : Set (ι → ℝ) :=
  { w | (∀ i ∈ S, 0 ≤ w i) ∧ (∀ i ∉ S, w i = 0) ∧ ∑ i ∈ S, w i = 1 }

theorem isCompact_stdSimplexOn {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    IsCompact (stdSimplexOn S) := by
  have hsub : stdSimplexOn S ⊆ Set.univ.pi (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    by_cases hi : i ∈ S
    · refine ⟨hw.1 i hi, ?_⟩
      have hle : w i ≤ ∑ j ∈ S, w j := Finset.single_le_sum hw.1 hi
      linarith [hw.2.2]
    · rw [hw.2.1 i hi]
      exact ⟨le_rfl, zero_le_one⟩
  have hclosed : IsClosed (stdSimplexOn S) := by
    have h1 : IsClosed { w : ι → ℝ | ∀ i ∈ S, 0 ≤ w i } := by
      have heq : { w : ι → ℝ | ∀ i ∈ S, 0 ≤ w i } =
          ⋂ i : ι, ⋂ _ : i ∈ S, { w : ι → ℝ | 0 ≤ w i } := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { w : ι → ℝ | ∀ i ∉ S, w i = 0 } := by
      have heq : { w : ι → ℝ | ∀ i ∉ S, w i = 0 } =
          ⋂ i : ι, ⋂ _ : i ∉ S, { w : ι → ℝ | w i = 0 } := by
        ext w; simp
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const
    have h3 : IsClosed { w : ι → ℝ | ∑ i ∈ S, w i = 1 } :=
      isClosed_eq (continuous_finset_sum' S (fun i (w : ι → ℝ) => w i) fun i _ => continuous_apply i)
        continuous_const
    have heq : stdSimplexOn S =
        ({ w : ι → ℝ | ∀ i ∈ S, 0 ≤ w i } ∩ { w : ι → ℝ | ∀ i ∉ S, w i = 0 }) ∩
        { w : ι → ℝ | ∑ i ∈ S, w i = 1 } := by
      ext w
      simp [stdSimplexOn, and_assoc]
    rw [heq]
    exact (h1.inter h2).inter h3
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Projection from a product with a compact set is a closed map on closed subsets. -/
theorem isClosed_snd_image_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {Z : Set (X × Y)} (hZ : IsClosed Z) :
    IsClosed (Prod.snd '' ((K ×ˢ Set.univ) ∩ Z)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K × Y → X × Y := fun p => (p.1.1, p.2)
  have hf : Continuous f := (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have heq : Prod.snd '' ((K ×ˢ Set.univ) ∩ Z) = Prod.snd '' (f ⁻¹' Z) := by
    ext y
    constructor
    · rintro ⟨⟨x, y'⟩, ⟨⟨hxK, _⟩, hZmem⟩, rfl⟩
      exact ⟨(⟨x, hxK⟩, y'), hZmem, rfl⟩
    · rintro ⟨⟨⟨x, hxK⟩, y'⟩, hZmem, rfl⟩
      exact ⟨(x, y'), ⟨⟨hxK, trivial⟩, hZmem⟩, rfl⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (hZ.preimage hf)

theorem isClosed_zero_mem_convexHull {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] :
    IsClosed { u : ι → E | (0 : E) ∈ convexHull ℝ (Set.range u) } := by
  classical
  let Δ : Set (ι → ℝ) := stdSimplexOn Finset.univ
  have hK : IsCompact Δ := isCompact_stdSimplexOn Finset.univ
  let Φ : (ι → ℝ) × (ι → E) → E := fun p => ∑ i : ι, p.1 i • p.2 i
  have hΦ : Continuous Φ :=
    continuous_finset_sum' Finset.univ (fun i (p : (ι → ℝ) × (ι → E)) => p.1 i • p.2 i) fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  let Z : Set ((ι → ℝ) × (ι → E)) := Φ ⁻¹' {0}
  have hZ : IsClosed Z := isClosed_singleton.preimage hΦ
  have heq : { u : ι → E | (0 : E) ∈ convexHull ℝ (Set.range u) } =
      Prod.snd '' ((Δ ×ˢ Set.univ) ∩ Z) := by
    ext u
    rw [Set.mem_ofPred_eq, mem_convexHull_range_iff_exists_weights]
    constructor
    · rintro ⟨w, hw0, hw1, hsum⟩
      refine ⟨(w, u), ⟨⟨⟨fun i _ => hw0 i, fun i hi => (hi (Finset.mem_univ i)).elim, hw1⟩,
        trivial⟩, hsum⟩, rfl⟩
    · rintro ⟨⟨w, u'⟩, ⟨⟨hw, _⟩, hsum⟩, rfl⟩
      exact ⟨w, fun i => hw.1 i (Finset.mem_univ i), hw.2.2, hsum⟩
  rw [heq]
  exact isClosed_snd_image_of_isCompact hK hZ

theorem isClosed_isTverbergPartition {d N : ℕ} (r : ℕ) (P : Finset (Finset (Fin N))) :
    IsClosed { a : Fin N → (Fin d → ℝ) | IsTverbergPartition r a P } := by
  classical
  by_cases hP : IsPartitionInto r P
  · by_cases hr : P.Nonempty
    · obtain ⟨S0, hS0⟩ := hr
      let Δ : Set (P → (Fin N → ℝ)) := Set.univ.pi (fun S : P => stdSimplexOn S.1)
      have hK : IsCompact Δ := isCompact_univ_pi fun S => isCompact_stdSimplexOn S.1
      let evalS : P → (P → (Fin N → ℝ)) × (Fin N → (Fin d → ℝ)) → (Fin d → ℝ) :=
        fun S p => ∑ i ∈ S.1, p.1 S i • p.2 i
      have hcont : ∀ S : P, Continuous (evalS S) := fun S =>
        continuous_finset_sum' S.1
          (fun i (p : (P → (Fin N → ℝ)) × (Fin N → (Fin d → ℝ))) => p.1 S i • p.2 i) fun i _ => by
            have h1 : Continuous (fun p : (P → (Fin N → ℝ)) × (Fin N → (Fin d → ℝ)) => p.1 S i) :=
              (continuous_apply i).comp ((continuous_apply S).comp continuous_fst)
            have h2 : Continuous (fun p : (P → (Fin N → ℝ)) × (Fin N → (Fin d → ℝ)) => p.2 i) :=
              (continuous_apply i).comp continuous_snd
            exact h1.smul h2
      let Z : Set ((P → (Fin N → ℝ)) × (Fin N → (Fin d → ℝ))) :=
        ⋂ S : P, { p | evalS S p = evalS ⟨S0, hS0⟩ p }
      have hZ : IsClosed Z :=
        isClosed_iInter fun S => isClosed_eq (hcont S) (hcont ⟨S0, hS0⟩)
      have heq : { a : Fin N → (Fin d → ℝ) | IsTverbergPartition r a P } =
          Prod.snd '' ((Δ ×ˢ Set.univ) ∩ Z) := by
        ext a
        simp only [Set.mem_ofPred_eq, IsTverbergPartition, hP, true_and, Set.mem_image,
          Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Prod.exists]
        constructor
        · rintro ⟨q, hq⟩
          have hwt : ∀ S : P, ∃ w : Fin N → ℝ, w ∈ stdSimplexOn S.1 ∧
              ∑ i ∈ S.1, w i • a i = q := by
            intro S
            rcases (mem_convexHull_image_iff_exists_weights S.1 a q).mp (hq S.1 S.2) with
              ⟨w, hw0, hw1, hsum⟩
            refine ⟨fun i => if i ∈ S.1 then w i else 0, ?_, ?_⟩
            · refine ⟨fun i hi => by simp [hi, hw0 i hi], fun i hi => by simp [hi], ?_⟩
              simpa using hw1
            · rw [← hsum]
              refine Finset.sum_congr rfl fun i hi => by simp [hi]
          choose ws hws_mem hws_eq using hwt
          refine ⟨ws, a, ⟨fun S _ => hws_mem S, ?_⟩, rfl⟩
          rw [Set.mem_iInter]
          intro S
          simp only [Set.mem_ofPred_eq, evalS]
          rw [hws_eq S, hws_eq ⟨S0, hS0⟩]
        · rintro ⟨ws, a', ⟨hws, hZmem⟩, rfl⟩
          refine ⟨evalS ⟨S0, hS0⟩ (ws, a'), fun S hS => ?_⟩
          rw [mem_convexHull_image_iff_exists_weights]
          have hwS : ws ⟨S, hS⟩ ∈ stdSimplexOn S := hws ⟨S, hS⟩ (Set.mem_univ _)
          have heqS : evalS ⟨S, hS⟩ (ws, a') = evalS ⟨S0, hS0⟩ (ws, a') := by
            have := Set.mem_iInter.mp hZmem ⟨S, hS⟩
            simpa using this
          exact ⟨ws ⟨S, hS⟩, hwS.1, hwS.2.2, heqS⟩
      rw [heq]
      exact isClosed_snd_image_of_isCompact hK hZ
    · have hconst : { a : Fin N → (Fin d → ℝ) | IsTverbergPartition r a P } = Set.univ := by
        ext a
        simp only [Set.mem_ofPred_eq, IsTverbergPartition, hP, true_and, Set.mem_univ, iff_true]
        refine ⟨0, fun S hS => (hr ⟨S, hS⟩).elim⟩
      rw [hconst]
      exact isClosed_univ
  · have hempty : { a : Fin N → (Fin d → ℝ) | IsTverbergPartition r a P } = ∅ := by
      ext a
      simp [IsTverbergPartition, hP]
    rw [hempty]
    exact isClosed_empty

/-- **Compactness limit theorem**: If `tverbergCount r a ≥ k` on a dense subset
`D ⊆ (ℝ^d)^N`, then `tverbergCount r a ≥ k` for every configuration `a`. -/
theorem tverbergCount_lower_of_dense {d N r k : ℕ}
    {D : Set (Fin N → (Fin d → ℝ))} (hdense : Dense D)
    (hbound : ∀ a ∈ D, k ≤ tverbergCount r a) :
    ∀ a : Fin N → (Fin d → ℝ), k ≤ tverbergCount r a := by
  intro a
  have ha_cl : a ∈ closure D := hdense a
  rw [mem_closure_iff_seq_limit] at ha_cl
  rcases ha_cl with ⟨u, huD, hutend⟩
  obtain ⟨C0, hinf⟩ := Finite.exists_infinite_fiber (fun n : ℕ => tverbergPartitions r (u n))
  have hinf' : { n : ℕ | tverbergPartitions r (u n) = C0 }.Infinite :=
    Set.infinite_coe_iff.mp hinf
  have hfreq : ∃ᶠ n in Filter.atTop, tverbergPartitions r (u n) = C0 := by
    rw [Filter.frequently_atTop]
    intro M
    by_contra hno
    push Not at hno
    have hsub : { n : ℕ | tverbergPartitions r (u n) = C0 } ⊆ Set.Iio M := by
      intro n hn
      by_contra hlt
      exact hno n (not_lt.mp hlt) hn
    exact hinf' ((Set.finite_Iio M).subset hsub)
  have hC0_card : k ≤ C0.card := by
    rcases hinf'.nonempty with ⟨n0, hn0⟩
    have hn0' : tverbergPartitions r (u n0) = C0 := hn0
    rw [← hn0']
    exact hbound (u n0) (huD n0)
  have hC0_sub : C0 ⊆ tverbergPartitions r a := by
    intro P hP
    rw [mem_tverbergPartitions_iff]
    have hclosed := isClosed_isTverbergPartition (d := d) (N := N) r P
    have hmem_freq : ∃ᶠ n in Filter.atTop, u n ∈ { b | IsTverbergPartition r b P } := by
      refine hfreq.mono fun n hn => ?_
      have : P ∈ tverbergPartitions r (u n) := by rwa [hn]
      exact mem_tverbergPartitions_iff.mp this
    exact hclosed.mem_of_frequently_of_tendsto hmem_freq hutend
  exact le_trans hC0_card (Finset.card_le_card hC0_sub)

/-! ### Multivariate polynomial nonvanishing sets are open and dense -/

theorem continuous_mvPolynomial_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : (fun x : σ → ℝ => MvPolynomial.eval x (MvPolynomial.C c)) = fun _ => c := by
      ext x; exact MvPolynomial.eval_C c
    rw [this]
    exact continuous_const
  | add f g hf hg =>
    have : (fun x : σ → ℝ => MvPolynomial.eval x (f + g)) =
        fun x => MvPolynomial.eval x f + MvPolynomial.eval x g := by
      ext x; exact map_add (MvPolynomial.eval x) f g
    rw [this]
    exact hf.add hg
  | mul_X f s hf =>
    have : (fun x : σ → ℝ => MvPolynomial.eval x (f * MvPolynomial.X s)) =
        fun x => MvPolynomial.eval x f * x s := by
      ext x
      rw [map_mul, MvPolynomial.eval_X]
    rw [this]
    exact hf.mul (continuous_apply s)

theorem isOpen_mvPolynomial_ne_zero {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    IsOpen { x : σ → ℝ | MvPolynomial.eval x p ≠ 0 } :=
  isOpen_ne.preimage (continuous_mvPolynomial_eval p)

private theorem mvPolynomial_fin0_eq_C (p : MvPolynomial (Fin 0) ℝ) (x : Fin 0 → ℝ) :
    p = MvPolynomial.C (MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hf hg
  | mul_X _ s _ => exact Fin.elim0 s

private theorem eval_finSuccEquiv_map {n : ℕ} (t : ℝ) (y : Fin n → ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval (Fin.cons t y) p =
      ((MvPolynomial.finSuccEquiv ℝ n p).map (MvPolynomial.eval y)).eval t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.eval_C, MvPolynomial.finSuccEquiv_apply,
      MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C, Polynomial.eval_C,
      MvPolynomial.eval_C]
  | add f g hf hg =>
    simp [map_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf]
    congr 1
    refine Fin.cases ?_ ?_ i
    · rw [MvPolynomial.eval_X, Fin.cons_zero, MvPolynomial.finSuccEquiv_X_zero,
        Polynomial.map_X, Polynomial.eval_X]
    · intro j
      rw [MvPolynomial.eval_X, Fin.cons_succ, MvPolynomial.finSuccEquiv_X_succ,
        Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X]

theorem dense_mvPolynomial_ne_zero_fin :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ), p ≠ 0 →
      Dense { x : Fin n → ℝ | MvPolynomial.eval x p ≠ 0 }
  | 0, p, hp => by
    have hval : ∀ x : Fin 0 → ℝ, MvPolynomial.eval x p ≠ 0 := by
      intro x hev
      apply hp
      rw [mvPolynomial_fin0_eq_C p x, hev, map_zero]
    have huniv : { x : Fin 0 → ℝ | MvPolynomial.eval x p ≠ 0 } = Set.univ := by
      ext x
      simp [hval x]
    rw [huniv]
    exact dense_univ
  | n + 1, p, hp => by
    let e := MvPolynomial.finSuccEquiv ℝ n
    let q : Polynomial (MvPolynomial (Fin n) ℝ) := e p
    have hq_ne : q ≠ 0 := by
      intro hq
      exact hp (e.injective (by simpa [q] using hq))
    have hlead_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hdense_tail := dense_mvPolynomial_ne_zero_fin q.leadingCoeff hlead_ne
    rw [Metric.dense_iff]
    intro x ε hε
    let xtail : Fin n → ℝ := fun i => x i.succ
    rcases Metric.dense_iff.mp hdense_tail xtail ε hε with ⟨ytail, hytail_dist, hytail_ne⟩
    let r : Polynomial ℝ := q.map (MvPolynomial.eval ytail)
    have hr_ne : r ≠ 0 := by
      intro hr
      have hcoeff : r.coeff q.natDegree = 0 := by rw [hr]; simp
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hcoeff
      exact hytail_ne hcoeff
    have hinf : (Set.Ioo (x 0 - ε) (x 0 + ε)).Infinite :=
      Set.Ioo_infinite (by linarith)
    have hfin : (r.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet _
    obtain ⟨t, ht_mem, ht_not_root⟩ := (hinf.sdiff hfin).nonempty
    have ht_eval : r.eval t ≠ 0 := by
      intro hev
      apply ht_not_root
      simp [Polynomial.mem_roots hr_ne, hev]
    refine ⟨Fin.cons t ytail, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, Real.dist_eq]
        exact abs_sub_lt_iff.mpr ⟨by linarith [ht_mem.2], by linarith [ht_mem.1]⟩
      · intro j
        simp only [Fin.cons_succ]
        have hdist_j : dist (ytail j) (xtail j) < ε :=
          (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hytail_dist) j
        simpa [xtail] using hdist_j
    · show MvPolynomial.eval (Fin.cons t ytail) p ≠ 0
      rw [eval_finSuccEquiv_map t ytail p]
      exact ht_eval

theorem dense_mvPolynomial_ne_zero {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℝ) (hp : p ≠ 0) :
    Dense { x : σ → ℝ | MvPolynomial.eval x p ≠ 0 } := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let q : MvPolynomial (Fin (Fintype.card σ)) ℝ := MvPolynomial.rename e p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    exact MvPolynomial.rename_injective e e.injective (by simpa [q] using h)
  have hd := dense_mvPolynomial_ne_zero_fin q hq
  let φ : (Fin (Fintype.card σ) → ℝ) → (σ → ℝ) := fun y => y ∘ e
  have hφ_cont : Continuous φ := continuous_pi fun s => continuous_apply (e s)
  have hφ_surj : Function.Surjective φ := fun x =>
    ⟨fun i => x (e.symm i), by ext s; simp [φ]⟩
  have hmap : φ '' { y | MvPolynomial.eval y q ≠ 0 } =
      { x : σ → ℝ | MvPolynomial.eval x p ≠ 0 } := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [φ, q, MvPolynomial.eval_rename] using hy
    · intro hx
      refine ⟨fun i => x (e.symm i), ?_, by ext s; simp [φ]⟩
      have hev : MvPolynomial.eval (fun i => x (e.symm i)) q = MvPolynomial.eval x p := by
        rw [MvPolynomial.eval_rename]
        have hcomp : (fun i => x (e.symm i)) ∘ e = x := by ext s; simp
        rw [hcomp]
      simpa [hev] using hx
  rw [← hmap]
  exact hφ_surj.denseRange.dense_image hφ_cont hd

/-- Finite intersection of open dense sets is open and dense. -/
theorem dense_biInter_open {X ι : Type*} [TopologicalSpace X]
    (S : Finset ι) (U : ι → Set X)
    (hopen : ∀ i ∈ S, IsOpen (U i)) (hdense : ∀ i ∈ S, Dense (U i)) :
    IsOpen (⋂ i ∈ S, U i) ∧ Dense (⋂ i ∈ S, U i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [isOpen_univ, dense_univ]
  | insert a s ha ih =>
    have h1 := ih (fun i hi => hopen i (Finset.mem_insert_of_mem hi))
      (fun i hi => hdense i (Finset.mem_insert_of_mem hi))
    have ha_o : IsOpen (U a) := hopen a (Finset.mem_insert_self a s)
    have ha_d : Dense (U a) := hdense a (Finset.mem_insert_self a s)
    have heq : (⋂ i ∈ insert a s, U i) = U a ∩ ⋂ i ∈ s, U i := by
      ext x
      simp
    rw [heq]
    exact ⟨ha_o.inter h1.1, ha_d.inter_of_isOpen_left h1.2 ha_o⟩

end SierksmaTv42
