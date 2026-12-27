module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Quasisymmetric Power-Sum Expansions and Composition Symmetry for Interval and Dyck Graphs

Statements of the main results from [the manuscript](https://doi.org/10.5281/zenodo.25075825),
proving Conjectures 11.1, 11.3, and 11.4 of Michele D'Adderio, Roberto Riccardi, and Viola
Siconolfi (*Combinatorial Theory* 5 (2025), no. 1), generalizing Conjectures 11.4 and 11.1
to all naturally labelled co-comparability graphs, recovering Athanasiadis's power-sum
formula, and certifying sharpness on minimal counterexamples.
-/

@[expose] public section

set_option warn.sorry false

namespace DAdderioDyck

/-! ## 1. Labelled Graphs -/

/-- A labelled simple graph on `Fin n`. -/
abbrev LabelledGraph (n : ℕ) := SimpleGraph (Fin n)

/-- The induced poset strict order `u <_P v ↔ u < v ∧ ¬ G.Adj u v`. -/
def ltP {n : ℕ} (G : LabelledGraph n) (u v : Fin n) : Prop :=
  u < v ∧ ¬ G.Adj u v

instance ltP.decidableRel {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] :
    DecidableRel (ltP G) :=
  fun u v => inferInstanceAs (Decidable (u < v ∧ ¬ G.Adj u v))

/-- Naturally labelled co-comparability graph (`<_P` is transitive). -/
def IsCoComp {n : ℕ} (G : LabelledGraph n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ G.Adj i j → ¬ G.Adj j k → ¬ G.Adj i k

/-- Naturally labelled interval graph. -/
def IsIntervalGraph {n : ℕ} (G : LabelledGraph n) : Prop :=
  ∀ i k j : Fin n, i < k → k ≤ j → G.Adj i j → G.Adj i k

/-- Vertex-order reversal `G^{flip}` of a labelled graph on `Fin n`. -/
def graphFlip {n : ℕ} (G : LabelledGraph n) : LabelledGraph n where
  Adj u v := G.Adj (Fin.rev u) (Fin.rev v)
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

/-- A Dyck graph (`G ∈ DG_n`) is an interval graph whose flip is also an interval graph. -/
def IsDyckGraph {n : ℕ} (G : LabelledGraph n) : Prop :=
  IsIntervalGraph G ∧ IsIntervalGraph (graphFlip G)

/-! ## 2. Compositions, Partitions, and Permutation Statistics -/

/-- A composition of `n` is a list of positive integers summing to `n`. -/
structure Composition (n : ℕ) where
  parts : List ℕ
  pos : ∀ a ∈ parts, 0 < a
  sum_eq : parts.sum = n

@[ext]
theorem Composition.ext {n : ℕ} {a b : Composition n} (h : a.parts = b.parts) : a = b :=
  @Composition.casesOn n (fun a => a.parts = b.parts → a = b) a
    (fun p1 h1 s1 =>
      @Composition.casesOn n (fun b => p1 = b.parts → Composition.mk p1 h1 s1 = b) b
        (fun p2 h2 s2 h =>
          @Eq.rec (List ℕ) p1
            (fun p2 _ => ∀ (h2 : ∀ a ∈ p2, 0 < a) (s2 : p2.sum = n),
              Composition.mk p1 h1 s1 = Composition.mk p2 h2 s2)
            (fun _ _ => rfl) p2 h h2 s2)) h

instance {n : ℕ} : DecidableEq (Composition n) :=
  fun a b => decidable_of_iff (a.parts = b.parts) ⟨fun h => Composition.ext h, congrArg _⟩

namespace Composition

/-- The sorted partition `λ(α)` obtained by sorting parts into weakly decreasing order. -/
def lambdaOf {n : ℕ} (α : Composition n) : Composition n where
  parts := α.parts.mergeSort (· ≥ ·)
  pos a ha := α.pos a ((List.mergeSort_perm α.parts (· ≥ ·)).subset ha)
  sum_eq := (List.mergeSort_perm α.parts (· ≥ ·)).sum_eq.trans α.sum_eq

/-- Start offset (0-indexed) of the `t`-th block of `α`. -/
def blockStart {n : ℕ} (α : Composition n) (t : ℕ) : ℕ :=
  (α.parts.take t).sum

/-- End offset (0-indexed, exclusive) of the `t`-th block of `α`. -/
def blockEnd {n : ℕ} (α : Composition n) (t : ℕ) : ℕ :=
  (α.parts.take (t + 1)).sum

lemma blockEnd_eq_add {n : ℕ} (α : Composition n) {t : ℕ} (ht : t < α.parts.length) :
    α.blockEnd t = α.blockStart t + α.parts[t] := by
  simp only [blockStart, blockEnd, List.take_add_one, List.getElem?_eq_getElem ht,
    Option.toList_some, List.sum_append, List.sum_singleton]

lemma blockEnd_le_n {n : ℕ} (α : Composition n) (t : ℕ) : α.blockEnd t ≤ n := by
  calc α.blockEnd t = (α.parts.take (t + 1)).sum := rfl
    _ ≤ (α.parts.take (t + 1)).sum + (α.parts.drop (t + 1)).sum := Nat.le_add_right _ _
    _ = α.parts.sum := by rw [← List.sum_append, List.take_append_drop]
    _ = n := α.sum_eq

/-- The cut set `cset(α) ⊆ Fin (n - 1)` of a composition `α`. -/
def cset {n : ℕ} (α : Composition n) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun i : Fin (n - 1) => ∃ t : Fin α.parts.length, α.blockEnd t.val = i.val + 1)

lemma length_le_sum_of_pos : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → l.length ≤ l.sum :=
  @List.rec ℕ (fun l => (∀ a ∈ l, 0 < a) → l.length ≤ l.sum)
    (fun _ => Nat.le_refl 0)
    (fun a t ih hpos =>
      Nat.le_trans (Nat.le_of_eq (Nat.add_comm t.length 1))
        (Nat.add_le_add (hpos a List.mem_cons_self)
          (ih (fun b hb => hpos b (List.mem_cons_of_mem a hb)))))

lemma mem_le_sum : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ≤ l.sum :=
  @List.rec ℕ (fun l => ∀ a, a ∈ l → a ≤ l.sum)
    (fun _ h => False.elim (List.not_mem_nil h))
    (fun x t ih a ha =>
      Or.elim (List.mem_cons.mp ha)
        (fun h => h ▸ Nat.le_add_right x t.sum)
        (fun h => Nat.le_trans (ih a h) (Nat.le_add_left t.sum x)))

def encodeComp (n : ℕ) (α : Composition n) : Fin (n + 1) × (Fin (n + 1) → Fin (n + 1)) :=
  (⟨α.parts.length, Nat.lt_succ_of_le (Nat.le_trans (length_le_sum_of_pos α.parts α.pos) (Nat.le_of_eq α.sum_eq))⟩,
   fun i =>
     if h : i.val < α.parts.length then
       ⟨α.parts[i.val]'h,
        Nat.lt_succ_of_le (Nat.le_trans (mem_le_sum α.parts (α.parts[i.val]'h) (List.getElem_mem h)) (Nat.le_of_eq α.sum_eq))⟩
     else ⟨0, Nat.zero_lt_succ n⟩)

lemma encodeComp_injective (n : ℕ) : Function.Injective (encodeComp n) :=
  fun α β h =>
    Composition.ext
      (List.ext_getElem
        (congrArg (fun p => p.1.val) h)
        (fun i h1 h2 =>
          let hi : i < n + 1 :=
            Nat.lt_trans h1 (Nat.lt_succ_of_le (Nat.le_trans (length_le_sum_of_pos α.parts α.pos) (Nat.le_of_eq α.sum_eq)))
          have hval : (encodeComp n α).2 ⟨i, hi⟩ = (encodeComp n β).2 ⟨i, hi⟩ :=
            congrFun (congrArg Prod.snd h) ⟨i, hi⟩
          have hL : ((encodeComp n α).2 ⟨i, hi⟩).val = α.parts[i]'h1 :=
            congrArg Fin.val (dite_eq_left h1)
          have hR : ((encodeComp n β).2 ⟨i, hi⟩).val = β.parts[i]'h2 :=
            congrArg Fin.val (dite_eq_left h2)
          hL.symm.trans ((congrArg Fin.val hval).trans hR)))

noncomputable instance instFintype (n : ℕ) : Fintype (Composition n) :=
  @Fintype.ofFinite (Composition n) (@Finite.of_injective _ _ (Finite.of_fintype _) (encodeComp n) (encodeComp_injective n))

/-- The centralizer size `z_α = ∏_{i ≥ 1} m_i! · i^{m_i}`. -/
def zList (l : List ℕ) : ℕ :=
  ∏ x ∈ l.toFinset, (l.count x).factorial * x ^ (l.count x)

/-- The centralizer size `z_α` of a composition. -/
def zComp {n : ℕ} (α : Composition n) : ℕ := zList α.parts

end Composition

/-- A partition of `n` is a composition with weakly decreasing parts. -/
structure Partition (n : ℕ) where
  toComp : Composition n
  sorted : toComp.parts.Pairwise (· ≥ ·)

@[ext]
theorem Partition.ext {n : ℕ} {a b : Partition n} (h : a.toComp = b.toComp) : a = b :=
  @Partition.casesOn n (fun a => a.toComp = b.toComp → a = b) a
    (fun c1 s1 =>
      @Partition.casesOn n (fun b => c1 = b.toComp → Partition.mk c1 s1 = b) b
        (fun c2 s2 h =>
          @Eq.rec (Composition n) c1
            (fun c2 _ => ∀ (s2 : c2.parts.Pairwise (· ≥ ·)), Partition.mk c1 s1 = Partition.mk c2 s2)
            (fun _ => rfl) c2 h s2)) h

instance {n : ℕ} : DecidableEq (Partition n) :=
  fun a b => decidable_of_iff (a.toComp = b.toComp) ⟨fun h => Partition.ext h, congrArg _⟩

noncomputable instance {n : ℕ} : Fintype (Partition n) :=
  Fintype.ofEquiv { α : Composition n // α.parts.Pairwise (· ≥ ·) }
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun p => ⟨p.toComp, p.sorted⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The set of edges of `G`, canonically oriented as ordered pairs `(u, v)` with `u < v`. -/
def edgeSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2)

/-- A coloring `κ : Fin n → ℕ` is proper if adjacent vertices receive distinct colors. -/
def ProperColoring {n : ℕ} (G : LabelledGraph n) (κ : Fin n → ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → κ u ≠ κ v

instance properColoring.decidable {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (κ : Fin n → ℕ) : Decidable (ProperColoring G κ) :=
  inferInstanceAs (Decidable (∀ u v : Fin n, G.Adj u v → κ u ≠ κ v))

/-- The set of `G`-coinversions `CoInv_G(κ)` of a coloring `κ`. -/
def coInvSetColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (κ : Fin n → ℕ) :
    Finset (Fin n × Fin n) :=
  (edgeSet G).filter (fun p => κ p.1 < κ p.2)

/-- The number of `G`-coinversions `coinv_G(κ)`. -/
def coInvCountColor {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (κ : Fin n → ℕ) : ℕ :=
  (coInvSetColor G κ).card

/-- Permutation `G`-inversions `widetilde{Inv}_G(σ)`. -/
def invSetTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n × Fin n) :=
  (edgeSet G).filter (fun p => σ.symm p.2 < σ.symm p.1)

/-- The permutation `G`-inversion count `widetilde{inv}_G(σ)`. -/
def invTilde {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) : ℕ :=
  (invSetTilde G σ).card

/-- The coloring associated to a permutation `π : Equiv.Perm (Fin n)`. -/
def permColor {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun x => (π x).val

lemma Composition.part_idx_lt {n : ℕ} (α : Composition n) (t : Fin α.parts.length) :
    t.val < α.parts.length := t.isLt

/-- The `t`-th contiguous segment of permutation `σ` cut according to composition `α`. -/
def segOfPerm {n : ℕ} (α : Composition n) (σ : Equiv.Perm (Fin n)) (t : Fin α.parts.length) :
    List (Fin n) :=
  (List.finRange (α.parts[t.val]'(α.part_idx_lt t))).map (fun j =>
    σ ⟨α.blockStart t.val + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (α.blockStart t.val))
        ((α.blockEnd_eq_add t.isLt).symm ▸ α.blockEnd_le_n t.val)⟩)

/-- A word `w` of vertices is `G`-admissible (`w ∈ N(V)`). -/
def IsAdmissibleSeg {n : ℕ} (G : LabelledGraph n) (w : List (Fin n)) : Prop :=
  (∀ i : ℕ, (hi : i + 1 < w.length) → ¬ ltP G (w[i + 1]'hi) (w[i]'(Nat.lt_of_succ_lt hi))) ∧
  (∀ r : ℕ, 0 < r → (hr : r < w.length) → ¬ ∀ s : ℕ, (hs : s < r) → ltP G (w[s]'(Nat.lt_trans hs hr)) (w[r]'hr))

instance instDecidableIsAdmissibleSeg {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (w : List (Fin n)) : Decidable (IsAdmissibleSeg G w) :=
  decidable_of_iff
    ((∀ i : Fin w.length, (hi : i.val + 1 < w.length) → ¬ ltP G (w[i.val + 1]'hi) (w[i.val]'i.isLt)) ∧
     (∀ r : Fin w.length, 0 < r.val → ¬ ∀ s : Fin r.val, ltP G (w[s.val]'(Nat.lt_trans s.isLt r.isLt)) (w[r.val]'r.isLt)))
    ⟨fun ⟨h1, h2⟩ => ⟨fun i hi => h1 ⟨i, Nat.lt_of_succ_lt hi⟩ hi,
        fun r hr hrlt hall => h2 ⟨r, hrlt⟩ hr (fun s => hall s.val s.isLt)⟩,
     fun ⟨h1, h2⟩ => ⟨fun i hi => h1 i.val hi,
        fun r hr hall => h2 r.val hr r.isLt (fun s hs => hall ⟨s, hs⟩)⟩⟩

/-- The set `N_{G, α}` of `α`-admissible permutations in `S_n`. -/
def NSet {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ t : Fin α.parts.length, IsAdmissibleSeg G (segOfPerm α σ t))

/-- The graph-inversion polynomial `N_{G, α}(q) ∈ ℤ[q]`. -/
noncomputable def NPoly {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Polynomial ℤ :=
  ∑ σ ∈ NSet G α, Polynomial.X ^ (invTilde G σ)

/-- The rational-coefficient version of `N_{G, α}(q)` in `ℚ[q]`. -/
noncomputable def NPolyQ {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] (α : Composition n) :
    Polynomial ℚ :=
  ∑ σ ∈ NSet G α, Polynomial.X ^ (invTilde G σ)

/-! ## 3. Quasisymmetric Bases, Power Sums, `ω`, `R_{G, S}`, and `χ_G` -/

noncomputable section

/-- The composition of nonzero exponents of a monomial `e : ℕ →₀ ℕ` read in increasing variable order. -/
def compOfMonomial (e : ℕ →₀ ℕ) : List ℕ :=
  (e.support.sort (· ≤ ·)).map e

/-- Canonical monomial `x_0^{α_0} x_1^{α_1} ⋯ x_{k-1}^{α_{k-1}}` associated to `α : Composition n`. -/
def canonMonomial {n : ℕ} (α : Composition n) : ℕ →₀ ℕ :=
  ∑ i : Fin α.parts.length, Finsupp.single i.val (α.parts[i.val]'(α.part_idx_lt i))

/-- Monomial quasisymmetric function `M_α ∈ MvPowerSeries ℕ R`. -/
def M_basis (R : Type*) [CommRing R] {n : ℕ} (α : Composition n) : MvPowerSeries ℕ R :=
  fun e => if compOfMonomial e = α.parts then 1 else 0

/-- Gessel's fundamental quasisymmetric function `L_{n, T} = ∑_{β : T ⊆ cset β} M_β`. -/
def L_basis (R : Type*) [CommRing R] (n : ℕ) (T : Finset (Fin (n - 1))) : MvPowerSeries ℕ R :=
  ∑ β ∈ Finset.univ.filter (fun β : Composition n => T ⊆ β.cset), M_basis R β

/-- Auxiliary accumulator for `π(γ) = ∏_{i=1}^m (γ_1 + ⋯ + γ_i)`. -/
def piListAcc (acc : ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: rest => (acc + a) * piListAcc (acc + a) rest

/-- Product of prefix sums `π(γ)` of a list `γ`. -/
def piList (l : List ℕ) : ℕ := piListAcc 0 l

/-- Sublist of parts of `α` whose blocks lie inside the `t`-th block of `β`. -/
def subCompParts {n : ℕ} (α β : Composition n) (t : Fin β.parts.length) : List ℕ :=
  ((List.finRange α.parts.length).filter (fun u =>
    decide (β.blockStart t.val ≤ α.blockStart u.val ∧ α.blockEnd u.val ≤ β.blockEnd t.val))).map
      (fun u => α.parts[u.val]'(α.part_idx_lt u))

/-- The coarsening weight `π(α, β) = ∏_{t=1}^{ℓ(β)} π(α^{(t)})`. -/
def piCoarsen {n : ℕ} (α β : Composition n) : ℕ :=
  ∏ t : Fin β.parts.length, piList (subCompParts α β t)

/-- Type-1 quasisymmetric power sum `Ψ_α = z_α ∑_{β ≥ α} (1 / π(α, β)) M_β`. -/
def Psi_basis (R : Type*) [CommRing R] [Algebra ℚ R] {n : ℕ} (α : Composition n) :
    MvPowerSeries ℕ R :=
  ∑ β ∈ Finset.univ.filter (fun β : Composition n => β.cset ⊆ α.cset),
    (algebraMap ℚ R ((α.zComp : ℚ) / (piCoarsen α β : ℚ))) • M_basis R β

/-- Power-sum symmetric function `p_m = ∑_{i ∈ ℕ} x_i^m` in `MvPowerSeries ℕ R`. -/
def pPow (R : Type*) [CommRing R] (m : ℕ) : MvPowerSeries ℕ R :=
  open Classical in
  fun e => if ∃ i : ℕ, e = Finsupp.single i m then 1 else 0

/-- Power-sum symmetric function `p_λ = ∏_{i=1}^{ℓ(λ)} p_{λ_i}`. -/
def p_basis (R : Type*) [CommRing R] {n : ℕ} (lam : Partition n) : MvPowerSeries ℕ R :=
  ∏ i : Fin lam.toComp.parts.length, pPow R (lam.toComp.parts[i.val]'(lam.toComp.part_idx_lt i))

/-- The subset involution `S ↦ n - ([n - 1] \ S)`. -/
def omegaSet (n : ℕ) (S : Finset (Fin (n - 1))) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun i : Fin (n - 1) => Fin.rev i ∉ S)

/-- The linear involution `ω` on degree-`n` quasisymmetric functions `QSym_n`. -/
def omegaQSym (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (F : MvPowerSeries ℕ R) : MvPowerSeries ℕ R :=
  ∑ β : Composition n,
    (MvPowerSeries.coeff (canonMonomial β) F) •
      (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (n - 1)) => β.cset ⊆ T),
        (algebraMap ℚ R ((-1 : ℚ) ^ (T \ β.cset).card)) • L_basis R n (omegaSet n T))

/-- The monomial content `x_κ` of a coloring `κ : Fin n → ℕ`. -/
def coloringContent {n : ℕ} (κ : Fin n → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (κ i) 1

/-- Lift a coloring valued in `e.support` to a coloring valued in `ℕ`. -/
def liftColor {n : ℕ} {e : ℕ →₀ ℕ} (f : Fin n → e.support) : Fin n → ℕ :=
  fun i => (f i).val

/-- The finite set of all colorings `κ : Fin n → ℕ` with content `e`. -/
def coloringsWithContent (n : ℕ) (e : ℕ →₀ ℕ) : Finset (Fin n → e.support) :=
  Finset.univ.filter (fun f => coloringContent (liftColor f) = e)

/-- The forest-level quasisymmetric function `R_{G, S}[X]` over a commutative ring `R`. -/
def R_G_S_over (R : Type*) [CommRing R] {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) : MvPowerSeries ℕ R :=
  fun e => (((coloringsWithContent n e).filter (fun f =>
    ProperColoring G (liftColor f) ∧ coInvSetColor G (liftColor f) = edgeSet G \ S)).card : R)

/-- The forest-level quasisymmetric function `R_{G, S}[X]` over `ℚ`. -/
abbrev R_G_S {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj]
    (S : Finset (Fin n × Fin n)) : MvPowerSeries ℕ ℚ :=
  R_G_S_over ℚ G S

/-- The chromatic quasisymmetric function `χ_G[X; q] ∈ MvPowerSeries ℕ (Polynomial ℚ)`. -/
def chiG {n : ℕ} (G : LabelledGraph n) [DecidableRel G.Adj] : MvPowerSeries ℕ (Polynomial ℚ) :=
  fun e => ∑ f ∈ (coloringsWithContent n e).filter (fun f => ProperColoring G (liftColor f)),
    (Polynomial.X : Polynomial ℚ) ^ (coInvCountColor G (liftColor f))

end

end DAdderioDyck

open DAdderioDyck

/-- Theorem 1 (Conjecture 11.4 of D'Adderio-Riccardi-Siconolfi, generalized to all naturally
labelled co-comparability graphs, including all interval graphs):
`ω R_{G, S}[X] = ∑_{α ⊨ n} (#{σ ∈ N_{G, α} | CoInv_G(σ⁻¹) = S} / z_α) Ψ_α`. -/
theorem dadderio_conj_11_4_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) {S : Finset (Fin n × Fin n)} (hS : S ⊆ edgeSet G) :
    omegaQSym ℚ n (R_G_S G S) =
      ∑ α : Composition n,
        ((((NSet G α).filter (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
          (α.zComp : ℚ)) •
          Psi_basis ℚ α := by
  sorry

/-- Corollary 2 (Conjecture 11.1 of D'Adderio-Riccardi-Siconolfi, generalized to all naturally
labelled co-comparability graphs, including all interval graphs):
`ω χ_G[X; q] = ∑_{α ⊨ n} (N_{G, α}(q) / z_α) Ψ_α`. -/
theorem dadderio_conj_11_1_cocomp {n : ℕ} (hn : 0 < n) {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsCoComp G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ α : Composition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
          Psi_basis (Polynomial ℚ) α := by
  sorry

/-- Theorems 3 and 4 (Conjecture 11.3 of D'Adderio-Riccardi-Siconolfi):
for every Dyck graph `G` and every composition `α`, `N_{G, α}(q) = N_{G, λ(α)}(q)`. -/
theorem dadderio_conj_11_3_dyck {n : ℕ} {G : LabelledGraph n} [DecidableRel G.Adj]
    (hG : IsDyckGraph G) (α : Composition n) :
    NPoly G α = NPoly G α.lambdaOf := by
  sorry

/-- Athanasiadis's power-sum formula for every Dyck graph `G` (`n ≥ 1`):
`ω χ_G[X; q] = ∑_{λ ⊢ n} (N_{G, λ}(q) / z_λ) p_λ`. -/
theorem dadderio_athanasiadis_power_sum_formula {n : ℕ} (hn : 0 < n) {G : LabelledGraph n}
    [DecidableRel G.Adj] (hG : IsDyckGraph G) :
    omegaQSym (Polynomial ℚ) n (chiG G) =
      ∑ lam : Partition n,
        (algebraMap ℚ (Polynomial ℚ) (1 / (lam.toComp.zComp : ℚ)) * NPolyQ G lam.toComp) •
          p_basis (Polynomial ℚ) lam := by
  sorry

/-- Examples 5.1 and 5.2 (Sharpness):
(1) Some 4-vertex naturally labelled interval graph is not a Dyck graph and fails Conjecture 11.3.
(2) Some 3-vertex non-co-comparability graph fails both Conjecture 11.1 and Conjecture 11.4. -/
theorem dadderio_sharpness :
    (∃ (G : LabelledGraph 4) (_ : DecidableRel G.Adj) (α : Composition 4),
      IsIntervalGraph G ∧ ¬ IsDyckGraph G ∧ NPoly G α ≠ NPoly G α.lambdaOf) ∧
    (∃ (G : LabelledGraph 3) (_ : DecidableRel G.Adj),
      ¬ IsCoComp G ∧
      omegaQSym (Polynomial ℚ) 3 (chiG G) ≠
        ∑ α : Composition 3,
          (algebraMap ℚ (Polynomial ℚ) (1 / (α.zComp : ℚ)) * NPolyQ G α) •
            Psi_basis (Polynomial ℚ) α ∧
      ∃ S : Finset (Fin 3 × Fin 3), S ⊆ edgeSet G ∧
        omegaQSym ℚ 3 (R_G_S G S) ≠
          ∑ α : Composition 3,
            ((((NSet G α).filter
              (fun σ => coInvSetColor G (permColor σ.symm) = S)).card : ℚ) /
                (α.zComp : ℚ)) •
              Psi_basis ℚ α) := by
  sorry
