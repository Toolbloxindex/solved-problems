module

public import WoodallStrictQuarter.Branchings
public import WoodallStrictQuarter.Unimodular
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

namespace WoodallStrictQuarter

open Digraph

/-!
# Spanning-Tree Polytope, Strict Separation, and Truncated Uncrossing (Sections 4.1-4.2)

This module formalizes:
- The spanning-tree polytope `spanningTreePolytope D ⊆ (E → ℝ)`.
- Dual quantities `redLoad`, `blueLoad`, `edgeWeight`, `totalWeight`, `maxWeight`,
  `treeReserve`, `dualCost`, and `imbalance`.
- Unified non-strict separation (`lem_reserve_nonstrict_sep`) and Lemma 4.1
  (`lem_strict_separation`) via `geometric_hahn_banach_compact_closed`.
- Lemma 4.2 (`lem_truncated_uncrossing`): truncated supermodular uncrossing of `max(j - 1, 0)`
  including full-set unions, reducing `B > C_*` to positive-cost separately laminar systems.
- Positive-homogeneous `ℕ → ℝ` lifting (`lift_nat_to_real_support`) via floor scaling
  `⌊(n + 1) m_U⌋₊ / (n + 1)`.
-/

section SpanningTreePolytope

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Indicator vector `1_T : E → ℝ` of an arc subset `T`. -/
def treeInd (T : Finset E) : E → ℝ :=
  fun e => if e ∈ T then 1 else 0

/-- The spanning-tree polytope `T(G) ⊆ [0, 1]^E`, defined as the convex hull of indicator vectors
of spanning trees of `D`. -/
def spanningTreePolytope (D : Digraph V E) : Set (E → ℝ) :=
  convexHull ℝ (treeInd '' {T : Finset E | D.IsSpanningTree T})

omit [DecidableEq V] [Fintype E] in
lemma treeInd_mem_spanningTreePolytope {D : Digraph V E} {T : Finset E}
    (hT : D.IsSpanningTree T) : treeInd T ∈ spanningTreePolytope D :=
  subset_convexHull ℝ _ ⟨T, hT, rfl⟩

omit [DecidableEq V] [Fintype E] in
lemma convex_spanningTreePolytope (D : Digraph V E) : Convex ℝ (spanningTreePolytope D) :=
  convex_convexHull ℝ _

omit [DecidableEq V] in
lemma isCompact_spanningTreePolytope (D : Digraph V E) : IsCompact (spanningTreePolytope D) :=
  (Set.toFinite _).isCompact_convexHull ℝ

lemma nonempty_spanningTreePolytope [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph) : (spanningTreePolytope D).Nonempty := by
  rcases exists_spanningTree_of_weaklyConnected hconn with ⟨T, _, hT⟩
  exact ⟨treeInd T, treeInd_mem_spanningTreePolytope hT⟩

omit [DecidableEq V] [Fintype E] in
lemma mem_spanningTreePolytope_bounds {D : Digraph V E} {p : E → ℝ}
    (hp : p ∈ spanningTreePolytope D) (e : E) : 0 ≤ p e ∧ p e ≤ 1 := by
  have hsub : treeInd '' {T : Finset E | D.IsSpanningTree T} ⊆
      {q : E → ℝ | 0 ≤ q e ∧ q e ≤ 1} := by
    rintro _ ⟨T, _, rfl⟩
    change 0 ≤ treeInd T e ∧ treeInd T e ≤ 1
    dsimp only [treeInd]
    split_ifs <;> norm_num
  have hconv : Convex ℝ {q : E → ℝ | 0 ≤ q e ∧ q e ≤ 1} := by
    intro q₁ h₁ q₂ h₂ a b ha hb hab
    change 0 ≤ (a • q₁ + b • q₂) e ∧ (a • q₁ + b • q₂) e ≤ 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [h₁.1, h₂.1], by nlinarith [h₁.2, h₂.2]⟩
  exact convexHull_min hsub hconv hp

omit [DecidableEq V] in
lemma sum_mul_ge_of_mem_spanningTreePolytope {D : Digraph V E} {p : E → ℝ}
    (hp : p ∈ spanningTreePolytope D) (w : E → ℝ) (c : ℝ)
    (hT : ∀ T : Finset E, D.IsSpanningTree T → c ≤ ∑ e ∈ T, w e) :
    c ≤ ∑ e : E, w e * p e := by
  have hsub : treeInd '' {T : Finset E | D.IsSpanningTree T} ⊆
      {q : E → ℝ | c ≤ ∑ e : E, w e * q e} := by
    rintro _ ⟨T, hTree, rfl⟩
    change c ≤ ∑ e : E, w e * treeInd T e
    have heq : ∑ e : E, w e * treeInd T e = ∑ e ∈ T, w e := by
      simp [treeInd, mul_ite, Finset.sum_ite_mem]
    rw [heq]
    exact hT T hTree
  have hconv : Convex ℝ {q : E → ℝ | c ≤ ∑ e : E, w e * q e} := by
    intro q₁ h₁ q₂ h₂ a b ha hb hab
    change c ≤ ∑ e : E, w e * (a • q₁ + b • q₂) e
    have h1 : c ≤ ∑ e : E, w e * q₁ e := h₁
    have h2 : c ≤ ∑ e : E, w e * q₂ e := h₂
    have hlin : ∑ e : E, w e * (a • q₁ + b • q₂) e =
        a * (∑ e : E, w e * q₁ e) + b * (∑ e : E, w e * q₂ e) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun e _ => by ring
    rw [hlin]
    have h1' := mul_le_mul_of_nonneg_left h1 ha
    have h2' := mul_le_mul_of_nonneg_left h2 hb
    have h3' : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  exact convexHull_min hsub hconv hp

end SpanningTreePolytope

/-! ### Dual quantities on mass pairs `(mR, mB)` -/

section DualQuantities

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Red arc load `r_e = ∑_{I : e ∈ outArcs I} mR I`. -/
def redLoad (D : Digraph V E) (mR : Finset V → ℝ) (e : E) : ℝ :=
  ∑ I : Finset V, if e ∈ D.outArcs I then mR I else 0

/-- Blue arc load `s_e = ∑_{F : e ∈ inArcs F} mB F`. -/
def blueLoad (D : Digraph V E) (mB : Finset V → ℝ) (e : E) : ℝ :=
  ∑ F : Finset V, if e ∈ D.inArcs F then mB F else 0

/-- Combined edge weight `w_e = max(r_e, s_e)`. -/
def edgeWeight (D : Digraph V E) (mR mB : Finset V → ℝ) (e : E) : ℝ :=
  max (redLoad D mR e) (blueLoad D mB e)

/-- Total edge weight `W = ∑_e w_e`. -/
def totalWeight (D : Digraph V E) (mR mB : Finset V → ℝ) : ℝ :=
  ∑ e : E, edgeWeight D mR mB e

/-- Maximum edge weight `M = max_e w_e` (0 if `E` is empty). -/
def maxWeight (D : Digraph V E) (mR mB : Finset V → ℝ) : ℝ :=
  if h : (Finset.univ : Finset E).Nonempty then
    Finset.univ.sup' h (edgeWeight D mR mB)
  else 0

/-- Total load imbalance `D_0 = ∑_e |r_e - s_e|`. -/
def imbalance (D : Digraph V E) (mR mB : Finset V → ℝ) : ℝ :=
  ∑ e : E, |redLoad D mR e - blueLoad D mB e|

/-- Dual cost `C_* = ∑_I max(jR I - 1, 0) mR I + ∑_F max(jB F - 1, 0) mB F`.
Note that in `ℕ`, `j - 1` already equals `max(j - 1, 0)`. -/
def dualCost (jR jB : Finset V → ℕ) (mR mB : Finset V → ℝ) : ℝ :=
  ∑ I : Finset V, ((jR I - 1 : ℕ) : ℝ) * mR I +
  ∑ F : Finset V, ((jB F - 1 : ℕ) : ℝ) * mB F

open Classical in
/-- Spanning-tree reserve `B = max_{T spanning tree} ∑_{e ∉ T} w_e = W - min_T w(T)`
(0 if no spanning tree exists). -/
noncomputable def treeReserve (D : Digraph V E) (mR mB : Finset V → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun T : Finset E => D.IsSpanningTree T).Nonempty then
    (Finset.univ.filter fun T : Finset E => D.IsSpanningTree T).sup' h
      (fun T => ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e)
  else 0

lemma redLoad_nonneg (D : Digraph V E) {mR : Finset V → ℝ} (hm : ∀ U, 0 ≤ mR U) (e : E) :
    0 ≤ redLoad D mR e :=
  Finset.sum_nonneg fun I _ => by split_ifs; exact hm I; exact le_refl 0

lemma blueLoad_nonneg (D : Digraph V E) {mB : Finset V → ℝ} (hm : ∀ U, 0 ≤ mB U) (e : E) :
    0 ≤ blueLoad D mB e :=
  Finset.sum_nonneg fun F _ => by split_ifs; exact hm F; exact le_refl 0

lemma edgeWeight_nonneg (D : Digraph V E) {mR mB : Finset V → ℝ}
    (hR : ∀ U, 0 ≤ mR U) (e : E) : 0 ≤ edgeWeight D mR mB e :=
  le_trans (redLoad_nonneg D hR e) (le_max_left _ _)

lemma redLoad_mono (D : Digraph V E) {mR₁ mR₂ : Finset V → ℝ}
    (hle : ∀ U, mR₁ U ≤ mR₂ U) (e : E) : redLoad D mR₁ e ≤ redLoad D mR₂ e :=
  Finset.sum_le_sum fun I _ => by split_ifs; exact hle I; exact le_refl 0

lemma blueLoad_mono (D : Digraph V E) {mB₁ mB₂ : Finset V → ℝ}
    (hle : ∀ U, mB₁ U ≤ mB₂ U) (e : E) : blueLoad D mB₁ e ≤ blueLoad D mB₂ e :=
  Finset.sum_le_sum fun F _ => by split_ifs; exact hle F; exact le_refl 0

lemma edgeWeight_mono (D : Digraph V E) {mR₁ mR₂ mB₁ mB₂ : Finset V → ℝ}
    (hR : ∀ U, mR₁ U ≤ mR₂ U) (hB : ∀ U, mB₁ U ≤ mB₂ U) (e : E) :
    edgeWeight D mR₁ mB₁ e ≤ edgeWeight D mR₂ mB₂ e :=
  max_le_max (redLoad_mono D hR e) (blueLoad_mono D hB e)

lemma redLoad_smul (D : Digraph V E) (c : ℝ) (mR : Finset V → ℝ) (e : E) :
    redLoad D (fun U => c * mR U) e = c * redLoad D mR e := by
  unfold redLoad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring

lemma blueLoad_smul (D : Digraph V E) (c : ℝ) (mB : Finset V → ℝ) (e : E) :
    blueLoad D (fun U => c * mB U) e = c * blueLoad D mB e := by
  unfold blueLoad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => by split_ifs <;> ring

lemma edgeWeight_smul (D : Digraph V E) {c : ℝ} (hc : 0 ≤ c) (mR mB : Finset V → ℝ) (e : E) :
    edgeWeight D (fun U => c * mR U) (fun U => c * mB U) e = c * edgeWeight D mR mB e := by
  unfold edgeWeight
  rw [redLoad_smul, blueLoad_smul, ← mul_max_of_nonneg _ _ hc]

omit [DecidableEq V] in
lemma dualCost_smul (jR jB : Finset V → ℕ) (c : ℝ) (mR mB : Finset V → ℝ) :
    dualCost jR jB (fun U => c * mR U) (fun U => c * mB U) = c * dualCost jR jB mR mB := by
  unfold dualCost
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring

lemma maxWeight_smul (D : Digraph V E) {c : ℝ} (hc : 0 ≤ c) (mR mB : Finset V → ℝ) :
    maxWeight D (fun U => c * mR U) (fun U => c * mB U) = c * maxWeight D mR mB := by
  unfold maxWeight
  split_ifs with hE
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro e he
      rw [edgeWeight_smul D hc]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' (edgeWeight D mR mB) he) hc
    · rcases Finset.exists_mem_eq_sup' hE (edgeWeight D mR mB) with ⟨e, he, hEq⟩
      rw [hEq, ← edgeWeight_smul D hc]
      exact Finset.le_sup' (edgeWeight D (fun U => c * mR U) (fun U => c * mB U)) he
  · ring

lemma le_maxWeight (D : Digraph V E) (mR mB : Finset V → ℝ) (e : E) :
    edgeWeight D mR mB e ≤ maxWeight D mR mB := by
  unfold maxWeight
  have hE : (Finset.univ : Finset E).Nonempty := ⟨e, Finset.mem_univ e⟩
  simp only [hE, ↓reduceDIte]
  exact Finset.le_sup' (edgeWeight D mR mB) (Finset.mem_univ e)

open Classical in
lemma treeReserve_eq_sub_min [Nonempty V] {D : Digraph V E} (hconn : D.IsWeaklyConnectedGraph)
    (mR mB : Finset V → ℝ) :
    (∀ T : Finset E, D.IsSpanningTree T →
      totalWeight D mR mB - ∑ e ∈ T, edgeWeight D mR mB e ≤ treeReserve D mR mB) ∧
    (∃ T : Finset E, D.IsSpanningTree T ∧
      totalWeight D mR mB - ∑ e ∈ T, edgeWeight D mR mB e = treeReserve D mR mB) := by
  have hne : (Finset.univ.filter fun T : Finset E => D.IsSpanningTree T).Nonempty := by
    rcases exists_spanningTree_of_weaklyConnected hconn with ⟨T, _, hT⟩
    exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  have hcomp : ∀ T : Finset E,
      totalWeight D mR mB - ∑ e ∈ T, edgeWeight D mR mB e =
      ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e := by
    intro T
    unfold totalWeight
    have hsplit : ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e +
        ∑ e ∈ T, edgeWeight D mR mB e = ∑ e : E, edgeWeight D mR mB e := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ T)]
    linarith
  have hres : treeReserve D mR mB =
      (Finset.univ.filter fun T : Finset E => D.IsSpanningTree T).sup' hne
        (fun T => ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e) := by
    unfold treeReserve
    simp only [hne, ↓reduceDIte]
  constructor
  · intro T hT
    rw [hcomp T, hres]
    exact Finset.le_sup' (fun T => ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
  · rcases Finset.exists_mem_eq_sup' hne (fun T => ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e) with
      ⟨T, hTm, hEq⟩
    exact ⟨T, (Finset.mem_filter.mp hTm).2, by rw [hcomp T, hres, ← hEq]⟩

lemma treeReserve_mono_of_edgeWeight_le [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph) {mR₁ mR₂ mB₁ mB₂ : Finset V → ℝ}
    (hle : ∀ e : E, edgeWeight D mR₁ mB₁ e ≤ edgeWeight D mR₂ mB₂ e) :
    treeReserve D mR₁ mB₁ ≤ treeReserve D mR₂ mB₂ := by
  rcases (treeReserve_eq_sub_min hconn mR₁ mB₁).2 with ⟨T, hT, hEq⟩
  have hle2 := (treeReserve_eq_sub_min hconn mR₂ mB₂).1 T hT
  have hcomp : ∀ (w : E → ℝ), ∑ e : E, w e - ∑ e ∈ T, w e = ∑ e ∈ Finset.univ \ T, w e := by
    intro w
    have hsplit : ∑ e ∈ Finset.univ \ T, w e + ∑ e ∈ T, w e = ∑ e : E, w e := by
      rw [← Finset.sum_union disjoint_sdiff_self_left, Finset.sdiff_union_of_subset (Finset.subset_univ T)]
    linarith
  rw [← hEq]
  dsimp only [totalWeight] at hle2 ⊢
  rw [hcomp (edgeWeight D mR₁ mB₁)]
  rw [hcomp (edgeWeight D mR₂ mB₂)] at hle2
  exact le_trans (Finset.sum_le_sum fun e _ => hle e) hle2

lemma treeReserve_smul [Nonempty V] {D : Digraph V E} (hconn : D.IsWeaklyConnectedGraph)
    {c : ℝ} (hc : 0 ≤ c) (mR mB : Finset V → ℝ) :
    treeReserve D (fun U => c * mR U) (fun U => c * mB U) = c * treeReserve D mR mB := by
  have h1 := treeReserve_eq_sub_min hconn mR mB
  have h2 := treeReserve_eq_sub_min hconn (fun U => c * mR U) (fun U => c * mB U)
  have hscale : ∀ T : Finset E,
      totalWeight D (fun U => c * mR U) (fun U => c * mB U) -
        ∑ e ∈ T, edgeWeight D (fun U => c * mR U) (fun U => c * mB U) e =
      c * (totalWeight D mR mB - ∑ e ∈ T, edgeWeight D mR mB e) := by
    intro T
    unfold totalWeight
    simp_rw [edgeWeight_smul D hc, ← Finset.mul_sum]
    ring
  apply le_antisymm
  · rcases h2.2 with ⟨T, hT, hEq⟩
    rw [← hEq, hscale T]
    exact mul_le_mul_of_nonneg_left (h1.1 T hT) hc
  · rcases h1.2 with ⟨T, hT, hEq⟩
    rw [← hEq, ← hscale T]
    exact h2.1 T hT

lemma imbalance_eq (D : Digraph V E) (mR mB : Finset V → ℝ) :
    imbalance D mR mB = 2 * totalWeight D mR mB - ∑ e : E, (redLoad D mR e + blueLoad D mB e) := by
  unfold imbalance totalWeight edgeWeight
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases le_total (redLoad D mR e) (blueLoad D mB e) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma sum_redLoad_eq_mul_outDeg (D : Digraph V E) (mR : Finset V → ℝ) :
    ∑ e : E, redLoad D mR e = ∑ I : Finset V, (D.outDeg I : ℝ) * mR I := by
  unfold redLoad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

lemma sum_blueLoad_eq_mul_inDeg (D : Digraph V E) (mB : Finset V → ℝ) :
    ∑ e : E, blueLoad D mB e = ∑ F : Finset V, (D.inDeg F : ℝ) * mB F := by
  unfold blueLoad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rfl

/-! #### Continuity of dual functionals -/

lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert b t hbt ih =>
    have hEq : (fun a => ∑ x ∈ insert b t, f x a) = (fun a => f b a + ∑ x ∈ t, f x a) := by
      funext a; exact Finset.sum_insert hbt
    rw [hEq]
    exact (hf b (Finset.mem_insert_self _ _)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => s.sup' hs (fun b => f b a)) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert b t hbt ih =>
    by_cases ht : t.Nonempty
    · have hEq : (fun a => (insert b t).sup' hs (fun x => f x a)) =
          (fun a => max (f b a) (t.sup' ht (fun x => f x a))) := by
        funext a; exact Finset.sup'_insert ht _
      rw [hEq]
      exact (hf b (Finset.mem_insert_self _ _)).max
        (ih ht (fun x hx => hf x (Finset.mem_insert_of_mem hx)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf b (Finset.mem_singleton_self b)

lemma continuous_redLoad (D : Digraph V E) (e : E) :
    Continuous (fun m : (Finset V → ℝ) × (Finset V → ℝ) => redLoad D m.1 e) := by
  unfold redLoad
  refine continuous_finset_sum_real _ _ fun I _ => ?_
  split_ifs
  · exact (continuous_apply I).comp continuous_fst
  · exact continuous_const

lemma continuous_blueLoad (D : Digraph V E) (e : E) :
    Continuous (fun m : (Finset V → ℝ) × (Finset V → ℝ) => blueLoad D m.2 e) := by
  unfold blueLoad
  refine continuous_finset_sum_real _ _ fun F _ => ?_
  split_ifs
  · exact (continuous_apply F).comp continuous_snd
  · exact continuous_const

lemma continuous_edgeWeight (D : Digraph V E) (e : E) :
    Continuous (fun m : (Finset V → ℝ) × (Finset V → ℝ) => edgeWeight D m.1 m.2 e) :=
  (continuous_redLoad D e).max (continuous_blueLoad D e)

lemma continuous_maxWeight (D : Digraph V E) :
    Continuous (fun m : (Finset V → ℝ) × (Finset V → ℝ) => maxWeight D m.1 m.2) := by
  unfold maxWeight
  split_ifs with hE
  · exact continuous_finset_sup' Finset.univ hE _ (fun e _ => continuous_edgeWeight D e)
  · exact continuous_const

omit [DecidableEq V] in
lemma continuous_dualCost (jR jB : Finset V → ℕ) :
    Continuous (fun m : (Finset V → ℝ) × (Finset V → ℝ) => dualCost jR jB m.1 m.2) := by
  unfold dualCost
  refine Continuous.add ?_ ?_
  · refine continuous_finset_sum_real _ _ fun I _ =>
      continuous_const.mul ((continuous_apply I).comp continuous_fst)
  · refine continuous_finset_sum_real _ _ fun F _ =>
      continuous_const.mul ((continuous_apply F).comp continuous_snd)

open Classical in
lemma continuous_treeReserve (D : Digraph V E) :
    Continuous (fun m : (Finset V → ℝ) × (Finset V → ℝ) => treeReserve D m.1 m.2) := by
  unfold treeReserve
  split_ifs with hT
  · refine continuous_finset_sup' _ hT _ fun T _ => ?_
    exact continuous_finset_sum_real _ _ fun e _ => continuous_edgeWeight D e
  · exact continuous_const

end DualQuantities

/-! ### Lemma 4.1: Strict and non-strict spanning-tree reserve separation -/

section Separation

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Unified non-strict spanning-tree reserve separation theorem (proved via
`geometric_hahn_banach_compact_closed`): if every nonnegative mass pair `(mR, mB)` supported on
`(Rrows, Brows)` satisfies `∑ vR * mR + ∑ vB * mB ≤ treeReserve D mR mB`, then there exist
`p ∈ spanningTreePolytope D` and `a, b ≥ 0` with `a + b = 1 - p` hitting all thresholds
`a(outArcs I) ≥ vR I` (`I ∈ Rrows`) and `b(inArcs F) ≥ vB F` (`F ∈ Brows`). -/
theorem lem_reserve_nonstrict_sep [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph)
    (Rrows Brows : Finset (Finset V)) (vR vB : Finset V → ℝ)
    (hdual : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      ∑ I ∈ Rrows, vR I * mR I + ∑ F ∈ Brows, vB F * mB F ≤ treeReserve D mR mB) :
    ∃ (p a b : E → ℝ),
      p ∈ spanningTreePolytope D ∧
      (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ a e + b e = 1 - p e) ∧
      (∀ I ∈ Rrows, vR I ≤ ∑ e ∈ D.outArcs I, a e) ∧
      (∀ F ∈ Brows, vB F ≤ ∑ e ∈ D.inArcs F, b e) := by
  classical
  let ι := ↥Rrows ⊕ ↥Brows
  -- Parameter polytope `Pset ⊆ (E → ℝ) × (E → ℝ) × (E → ℝ)`.
  let Pset : Set ((E → ℝ) × (E → ℝ) × (E → ℝ)) :=
    {x | x.1 ∈ spanningTreePolytope D ∧
      (∀ e, 0 ≤ x.2.1 e) ∧ (∀ e, 0 ≤ x.2.2 e) ∧ (∀ e, x.2.1 e + x.2.2 e = 1 - x.1 e)}
  have hPset_conv : Convex ℝ Pset := by
    intro x hx y hy t s ht hs hts
    refine ⟨convex_spanningTreePolytope D hx.1 hy.1 ht hs hts, ?_, ?_, ?_⟩
    · intro e; dsimp; nlinarith [hx.2.1 e, hy.2.1 e]
    · intro e; dsimp; nlinarith [hx.2.2.1 e, hy.2.2.1 e]
    · intro e; dsimp; nlinarith [hx.2.2.2 e, hy.2.2.2 e]
  have hPset_compact : IsCompact Pset := by
    let Box : Set ((E → ℝ) × (E → ℝ) × (E → ℝ)) :=
      spanningTreePolytope D ×ˢ ((Set.pi Set.univ fun _ : E => Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : E => Set.Icc (0 : ℝ) 1))
    have hBox_comp : IsCompact Box :=
      (isCompact_spanningTreePolytope D).prod
        ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
    have hsub : Pset ⊆ Box := by
      intro x hx
      refine ⟨hx.1, ⟨fun e _ => ?_, fun e _ => ?_⟩⟩
      · have hp := mem_spanningTreePolytope_bounds hx.1 e
        exact ⟨hx.2.1 e, by linarith [hx.2.2.1 e, hx.2.2.2 e, hp.1]⟩
      · have hp := mem_spanningTreePolytope_bounds hx.1 e
        exact ⟨hx.2.2.1 e, by linarith [hx.2.1 e, hx.2.2.2 e, hp.1]⟩
    have hclosed : IsClosed Pset := by
      have h1 : IsClosed {x : (E → ℝ) × (E → ℝ) × (E → ℝ) | x.1 ∈ spanningTreePolytope D} :=
        (isCompact_spanningTreePolytope D).isClosed.preimage continuous_fst
      have h2 : IsClosed {x : (E → ℝ) × (E → ℝ) × (E → ℝ) | ∀ e, 0 ≤ x.2.1 e} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun e =>
          isClosed_le (continuous_const (X := (E → ℝ) × (E → ℝ) × (E → ℝ)))
            ((continuous_apply e).comp (continuous_fst.comp continuous_snd))
      have h3 : IsClosed {x : (E → ℝ) × (E → ℝ) × (E → ℝ) | ∀ e, 0 ≤ x.2.2 e} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun e =>
          isClosed_le (continuous_const (X := (E → ℝ) × (E → ℝ) × (E → ℝ)))
            ((continuous_apply e).comp (continuous_snd.comp continuous_snd))
      have h4 : IsClosed {x : (E → ℝ) × (E → ℝ) × (E → ℝ) | ∀ e, x.2.1 e + x.2.2 e = 1 - x.1 e} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun e =>
          isClosed_eq
            (f := fun x : (E → ℝ) × (E → ℝ) × (E → ℝ) => x.2.1 e + x.2.2 e)
            (g := fun x : (E → ℝ) × (E → ℝ) × (E → ℝ) => 1 - x.1 e)
            (((continuous_apply e).comp (continuous_fst.comp continuous_snd)).add
              ((continuous_apply e).comp (continuous_snd.comp continuous_snd)))
            (continuous_const.sub ((continuous_apply e).comp continuous_fst))
      exact h1.inter (h2.inter (h3.inter h4))
    exact hBox_comp.of_isClosed_subset hclosed hsub
  -- Linear map `Φ` sending `(p, a, b)` to the row-value vector `((a(outArcs I)), (b(inArcs F)))`.
  let Φ : ((E → ℝ) × (E → ℝ) × (E → ℝ)) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x idx => match idx with
        | Sum.inl I => ∑ e ∈ D.outArcs I.1, x.2.1 e
        | Sum.inr F => ∑ e ∈ D.inArcs F.1, x.2.2 e
      map_add' := fun x y => by
        funext idx; cases idx <;> simp [Finset.sum_add_distrib]
      map_smul' := fun r x => by
        funext idx; cases idx <;> simp [Finset.mul_sum] }
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun idx => ?_
    cases idx with
    | inl I =>
      exact continuous_finset_sum_real _ _ fun e _ =>
        (continuous_apply e).comp (continuous_fst.comp continuous_snd)
    | inr F =>
      exact continuous_finset_sum_real _ _ fun e _ =>
        (continuous_apply e).comp (continuous_snd.comp continuous_snd)
  let K : Set (ι → ℝ) := Φ '' Pset
  have hK_conv : Convex ℝ K := hPset_conv.linear_image Φ
  have hK_comp : IsCompact K := hPset_compact.image hΦ_cont
  let v : ι → ℝ := fun idx => match idx with
    | Sum.inl I => vR I.1
    | Sum.inr F => vB F.1
  let Qv : Set (ι → ℝ) := {y : ι → ℝ | ∀ idx : ι, v idx ≤ y idx}
  have hQv_conv : Convex ℝ Qv := by
    intro y₁ h₁ y₂ h₂ t s ht hs hts idx
    change v idx ≤ (t • y₁ + s • y₂) idx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1' := mul_le_mul_of_nonneg_left (h₁ idx) ht
    have h2' := mul_le_mul_of_nonneg_left (h₂ idx) hs
    have h3' : t * v idx + s * v idx = v idx := by rw [← add_mul, hts, one_mul]
    linarith
  have hQv_closed : IsClosed Qv := by
    simpa [Qv, Set.ofPred_forall] using isClosed_iInter fun idx =>
      isClosed_le continuous_const (continuous_apply idx)
  -- Show `K ∩ Qv` is nonempty; otherwise separate them by a hyperplane.
  by_contra hnone
  have hdisj : Disjoint K Qv := by
    rw [Set.disjoint_left]
    rintro y ⟨⟨p, a, b⟩, hx, rfl⟩ hy
    apply hnone
    refine ⟨p, a, b, hx.1, fun e => ⟨hx.2.1 e, hx.2.2.1 e, hx.2.2.2 e⟩, ?_, ?_⟩
    · intro I hI; exact hy (Sum.inl ⟨I, hI⟩)
    · intro F hF; exact hy (Sum.inr ⟨F, hF⟩)
  obtain ⟨f, u, w, hfu, huw, hfw⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hQv_conv hQv_closed hdisj
  let c : ι → ℝ := fun idx => f (Pi.single idx 1)
  have hf_eq : ∀ y : ι → ℝ, f y = ∑ idx : ι, c idx * y idx := by
    intro y
    have hy : y = ∑ idx : ι, y idx • Pi.single idx (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- Nonnegativity `c idx ≥ 0` because `Qv` is an upper orthant.
  have hc_nonneg : ∀ idx : ι, 0 ≤ c idx := by
    intro idx
    by_contra hneg
    push Not at hneg
    let t : ℝ := (|f v| + |w| + 1) / (-c idx)
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    let y : ι → ℝ := v + t • Pi.single idx 1
    have hy : y ∈ Qv := by
      intro j
      change v j ≤ (v + t • (Pi.single idx (1 : ℝ) : ι → ℝ)) j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = idx
      · subst hj; simp only [Pi.single_eq_same]; linarith
      · simp only [Pi.single_eq_of_ne hj]; linarith
    have hlt := hfw y hy
    have hfy : f y = f v + t * c idx := by
      simp [y, map_add, map_smul, c]
    have htc : t * c idx = -(|f v| + |w| + 1) := by
      dsimp only [t]
      have hne0 : c idx ≠ 0 := by linarith
      field_simp [hne0]
    have hfv_le : f v ≤ |f v| := le_abs_self _
    have hw_le : -w ≤ |w| := neg_le_abs _
    linarith
  -- Extract nonnegative mass pair `(mR, mB)` supported on `(Rrows, Brows)`.
  let mR : Finset V → ℝ := fun I => if h : I ∈ Rrows then c (Sum.inl ⟨I, h⟩) else 0
  let mB : Finset V → ℝ := fun F => if h : F ∈ Brows then c (Sum.inr ⟨F, h⟩) else 0
  have hmR_nn : ∀ U, 0 ≤ mR U := fun U => by
    dsimp only [mR]; split_ifs; exact hc_nonneg _; exact le_refl 0
  have hmR_supp : ∀ U, U ∉ Rrows → mR U = 0 := fun U hU => by
    dsimp only [mR]; split_ifs; rfl
  have hmB_nn : ∀ U, 0 ≤ mB U := fun U => by
    dsimp only [mB]; split_ifs; exact hc_nonneg _; exact le_refl 0
  have hmB_supp : ∀ U, U ∉ Brows → mB U = 0 := fun U hU => by
    dsimp only [mB]; split_ifs; rfl
  -- Evaluate `f v` and compare against `treeReserve D mR mB`.
  have hfv_eq : f v = ∑ I ∈ Rrows, vR I * mR I + ∑ F ∈ Brows, vB F * mB F := by
    rw [hf_eq v, Fintype.sum_sum_type]
    congr 1
    · rw [← Finset.sum_attach Rrows]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [v, mR, I.2, mul_comm]
    · rw [← Finset.sum_attach Brows]
      refine Finset.sum_congr rfl fun F _ => ?_
      simp [v, mB, F.2, mul_comm]
  have hv_mem : v ∈ Qv := fun _ => le_refl _
  have hw_lt : w < ∑ I ∈ Rrows, vR I * mR I + ∑ F ∈ Brows, vB F * mB F := by
    rw [← hfv_eq]; exact hfw v hv_mem
  have hres_ge := hdual mR mB hmR_nn hmR_supp hmB_nn hmB_supp
  rcases (treeReserve_eq_sub_min hconn mR mB).2 with ⟨T, hT, hT_eq⟩
  -- Construct `(p, a, b) ∈ Pset` achieving `f (Φ (p, a, b)) = treeReserve D mR mB`.
  let p : E → ℝ := treeInd T
  let a : E → ℝ := fun e => if e ∈ T then 0 else if blueLoad D mB e ≤ redLoad D mR e then 1 else 0
  let b : E → ℝ := fun e => if e ∈ T then 0 else if blueLoad D mB e ≤ redLoad D mR e then 0 else 1
  have hx_mem : (p, a, b) ∈ Pset := by
    refine ⟨treeInd_mem_spanningTreePolytope hT, ?_, ?_, ?_⟩
    · intro e; dsimp only [a]; split_ifs <;> norm_num
    · intro e; dsimp only [b]; split_ifs <;> norm_num
    · intro e; dsimp only [p, a, b, treeInd]; split_ifs <;> norm_num
  have hfx_lt : f (Φ (p, a, b)) < u := hfu _ ⟨(p, a, b), hx_mem, rfl⟩
  have hfx_eq : f (Φ (p, a, b)) = treeReserve D mR mB := by
    rw [hf_eq (Φ (p, a, b)), Fintype.sum_sum_type]
    have hred_term : ∑ I : ↥Rrows, c (Sum.inl I) * Φ (p, a, b) (Sum.inl I) =
        ∑ e : E, redLoad D mR e * a e := by
      have h1 : ∑ I : ↥Rrows, c (Sum.inl I) * (∑ e ∈ D.outArcs I.1, a e) =
          ∑ I : Finset V, mR I * (∑ e ∈ D.outArcs I, a e) := by
        rw [← Finset.sum_subset (Finset.subset_univ Rrows)
          (fun I _ hI => by rw [hmR_supp I hI, zero_mul]), ← Finset.sum_attach Rrows]
        refine Finset.sum_congr rfl fun I _ => by simp [mR, I.2]
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1]
      have h2 : ∑ I : Finset V, mR I * (∑ e ∈ D.outArcs I, a e) =
          ∑ I : Finset V, ∑ e : E, (if e ∈ D.outArcs I then mR I else 0) * a e := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.mul_sum]
        have : ∑ e : E, (if e ∈ D.outArcs I then mR I else 0) * a e =
            ∑ e : E, if e ∈ D.outArcs I then mR I * a e else 0 :=
          Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [this, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by rw [redLoad, Finset.sum_mul]
    have hblue_term : ∑ F : ↥Brows, c (Sum.inr F) * Φ (p, a, b) (Sum.inr F) =
        ∑ e : E, blueLoad D mB e * b e := by
      have h1 : ∑ F : ↥Brows, c (Sum.inr F) * (∑ e ∈ D.inArcs F.1, b e) =
          ∑ F : Finset V, mB F * (∑ e ∈ D.inArcs F, b e) := by
        rw [← Finset.sum_subset (Finset.subset_univ Brows)
          (fun F _ hF => by rw [hmB_supp F hF, zero_mul]), ← Finset.sum_attach Brows]
        refine Finset.sum_congr rfl fun F _ => by simp [mB, F.2]
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h1]
      have h2 : ∑ F : Finset V, mB F * (∑ e ∈ D.inArcs F, b e) =
          ∑ F : Finset V, ∑ e : E, (if e ∈ D.inArcs F then mB F else 0) * b e := by
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [Finset.mul_sum]
        have : ∑ e : E, (if e ∈ D.inArcs F then mB F else 0) * b e =
            ∑ e : E, if e ∈ D.inArcs F then mB F * b e else 0 :=
          Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
        rw [this, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => by rw [blueLoad, Finset.sum_mul]
    rw [hred_term, hblue_term, ← Finset.sum_add_distrib, ← hT_eq]
    have hcomp : totalWeight D mR mB - ∑ e ∈ T, edgeWeight D mR mB e =
        ∑ e : E, if e ∈ T then (0 : ℝ) else edgeWeight D mR mB e := by
      unfold totalWeight
      have hsplit : ∑ e : E, (if e ∈ T then (0 : ℝ) else edgeWeight D mR mB e) +
          ∑ e ∈ T, edgeWeight D mR mB e = ∑ e : E, edgeWeight D mR mB e := by
        have hTsum : ∑ e ∈ T, edgeWeight D mR mB e =
            ∑ e : E, if e ∈ T then edgeWeight D mR mB e else 0 := by
          simp [Finset.sum_ite_mem]
        rw [hTsum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      linarith
    rw [hcomp]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [a, b, edgeWeight]
    by_cases heT : e ∈ T
    · simp [heT]
    · by_cases hle : blueLoad D mB e ≤ redLoad D mR e
      · simp [heT, hle]
      · simp [heT, hle, le_of_not_ge hle]
  linarith

/-- Lemma 4.1 (Strict separation criterion): if every nonzero nonnegative mass pair `(mR, mB)`
supported on `(Rrows, Brows)` satisfies `dualCost jR jB mR mB < treeReserve D mR mB`, then there
exist `p ∈ spanningTreePolytope D` and `a, b ≥ 0` with `a + b = 1 - p` satisfying the strict
reserve inequalities `a(outArcs I) > jR I - 1` (`I ∈ Rrows`) and `b(inArcs F) > jB F - 1`
(`F ∈ Brows`). -/
theorem lem_strict_separation [Nonempty V] {D : Digraph V E}
    (hconn : D.IsWeaklyConnectedGraph)
    (Rrows Brows : Finset (Finset V)) (jR jB : Finset V → ℕ)
    (hstrict : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost jR jB mR mB < treeReserve D mR mB) :
    ∃ (p a b : E → ℝ),
      p ∈ spanningTreePolytope D ∧
      (∀ e, 0 ≤ a e ∧ 0 ≤ b e ∧ a e + b e = 1 - p e) ∧
      (∀ I ∈ Rrows, ((jR I - 1 : ℕ) : ℝ) < ∑ e ∈ D.outArcs I, a e) ∧
      (∀ F ∈ Brows, ((jB F - 1 : ℕ) : ℝ) < ∑ e ∈ D.inArcs F, b e) := by
  classical
  -- Handle empty row set case directly.
  by_cases hemp : Rrows = ∅ ∧ Brows = ∅
  · rcases exists_spanningTree_of_weaklyConnected hconn with ⟨T, _, hT⟩
    refine ⟨treeInd T, fun e => 1 - treeInd T e, fun _ => 0, treeInd_mem_spanningTreePolytope hT,
      fun e => ⟨by dsimp [treeInd]; split_ifs <;> norm_num, le_refl 0, by ring⟩,
      fun I hI => by rw [hemp.1] at hI; exact (Finset.notMem_empty I hI).elim,
      fun F hF => by rw [hemp.2] at hF; exact (Finset.notMem_empty F hF).elim⟩
  -- Otherwise, the unit simplex `Simplex` of nonnegative masses on `(Rrows, Brows)` is nonempty and compact.
  let Simplex : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
    {m | (∀ U, 0 ≤ m.1 U) ∧ (∀ U, U ∉ Rrows → m.1 U = 0) ∧
      (∀ U, 0 ≤ m.2 U) ∧ (∀ U, U ∉ Brows → m.2 U = 0) ∧
      ∑ I ∈ Rrows, m.1 I + ∑ F ∈ Brows, m.2 F = 1}
  have hSimplex_ne : Simplex.Nonempty := by
    by_cases hR : Rrows.Nonempty
    · rcases hR with ⟨I₀, hI₀⟩
      refine ⟨(fun U => if U = I₀ then 1 else 0, fun _ => 0), ?_, ?_, ?_, ?_, ?_⟩
      · intro U; dsimp only; split_ifs <;> norm_num
      · intro U hU; dsimp only; split_ifs with h; exact (hU (h ▸ hI₀)).elim; rfl
      · intro _; exact le_refl 0
      · intro _ _; rfl
      · simp [hI₀]
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      have hB : Brows.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => hemp ⟨hR, h⟩
      rcases hB with ⟨F₀, hF₀⟩
      refine ⟨(fun _ => 0, fun U => if U = F₀ then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact le_refl 0
      · intro _ _; rfl
      · intro U; dsimp only; split_ifs <;> norm_num
      · intro U hU; dsimp only; split_ifs with h; exact (hU (h ▸ hF₀)).elim; rfl
      · simp [hR, hF₀]
  have hSimplex_comp : IsCompact Simplex := by
    let Box : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
      (Set.pi Set.univ fun _ : Finset V => Set.Icc (0 : ℝ) 1) ×ˢ
      (Set.pi Set.univ fun _ : Finset V => Set.Icc (0 : ℝ) 1)
    have hBox : IsCompact Box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub : Simplex ⊆ Box := by
      intro m hm
      refine ⟨fun U _ => ⟨hm.1 U, ?_⟩, fun U _ => ⟨hm.2.2.1 U, ?_⟩⟩
      · by_cases hU : U ∈ Rrows
        · have hle1 : m.1 U ≤ ∑ I ∈ Rrows, m.1 I :=
            Finset.single_le_sum (fun I _ => hm.1 I) hU
          have hnn2 : 0 ≤ ∑ F ∈ Brows, m.2 F := Finset.sum_nonneg fun F _ => hm.2.2.1 F
          linarith [hm.2.2.2.2]
        · rw [hm.2.1 U hU]; norm_num
      · by_cases hU : U ∈ Brows
        · have hle2 : m.2 U ≤ ∑ F ∈ Brows, m.2 F :=
            Finset.single_le_sum (fun F _ => hm.2.2.1 F) hU
          have hnn1 : 0 ≤ ∑ I ∈ Rrows, m.1 I := Finset.sum_nonneg fun I _ => hm.1 I
          linarith [hm.2.2.2.2]
        · rw [hm.2.2.2.1 U hU]; norm_num
    have hcl : IsClosed Simplex := by
      have h1 : IsClosed {m : (Finset V → ℝ) × (Finset V → ℝ) | ∀ U, 0 ≤ m.1 U} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun U =>
          isClosed_le (continuous_const (X := (Finset V → ℝ) × (Finset V → ℝ)))
            ((continuous_apply U).comp continuous_fst)
      have h2 : IsClosed {m : (Finset V → ℝ) × (Finset V → ℝ) | ∀ U, U ∉ Rrows → m.1 U = 0} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun U =>
          isClosed_iInter fun _ => isClosed_eq ((continuous_apply U).comp continuous_fst) continuous_const
      have h3 : IsClosed {m : (Finset V → ℝ) × (Finset V → ℝ) | ∀ U, 0 ≤ m.2 U} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun U =>
          isClosed_le (continuous_const (X := (Finset V → ℝ) × (Finset V → ℝ)))
            ((continuous_apply U).comp continuous_snd)
      have h4 : IsClosed {m : (Finset V → ℝ) × (Finset V → ℝ) | ∀ U, U ∉ Brows → m.2 U = 0} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun U =>
          isClosed_iInter fun _ => isClosed_eq ((continuous_apply U).comp continuous_snd) continuous_const
      have h5 : IsClosed {m : (Finset V → ℝ) × (Finset V → ℝ) |
          ∑ I ∈ Rrows, m.1 I + ∑ F ∈ Brows, m.2 F = 1} :=
        isClosed_eq
          ((continuous_finset_sum_real _ _ fun I _ => (continuous_apply I).comp continuous_fst).add
            (continuous_finset_sum_real _ _ fun F _ => (continuous_apply F).comp continuous_snd))
          continuous_const
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    exact hBox.of_isClosed_subset hcl hsub
  let gap : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ :=
    fun m => treeReserve D m.1 m.2 - dualCost jR jB m.1 m.2
  have hgap_cont : Continuous gap := (continuous_treeReserve D).sub (continuous_dualCost jR jB)
  rcases hSimplex_comp.exists_isMinOn hSimplex_ne hgap_cont.continuousOn with ⟨m₀, hm₀, hmin⟩
  let δ : ℝ := gap m₀
  have hδ_pos : 0 < δ := by
    have hnz : (∃ U, 0 < m₀.1 U) ∨ (∃ U, 0 < m₀.2 U) := by
      by_contra h0
      push Not at h0
      have h1 : ∑ I ∈ Rrows, m₀.1 I = 0 :=
        Finset.sum_eq_zero fun I _ => le_antisymm (h0.1 I) (hm₀.1 I)
      have h2 : ∑ F ∈ Brows, m₀.2 F = 0 :=
        Finset.sum_eq_zero fun F _ => le_antisymm (h0.2 F) (hm₀.2.2.1 F)
      linarith [hm₀.2.2.2.2]
    have hlt := hstrict m₀.1 m₀.2 hm₀.1 hm₀.2.1 hm₀.2.2.1 hm₀.2.2.2.1 hnz
    dsimp only [δ, gap]
    linarith
  let vR : Finset V → ℝ := fun I => ((jR I - 1 : ℕ) : ℝ) + δ / 2
  let vB : Finset V → ℝ := fun F => ((jB F - 1 : ℕ) : ℝ) + δ / 2
  have hdual : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ Rrows → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ Brows → mB U = 0) →
      ∑ I ∈ Rrows, vR I * mR I + ∑ F ∈ Brows, vB F * mB F ≤ treeReserve D mR mB := by
    intro mR mB hRnn hRsupp hBnn hBsupp
    let L : ℝ := ∑ I ∈ Rrows, mR I + ∑ F ∈ Brows, mB F
    have hL_nn : 0 ≤ L := add_nonneg (Finset.sum_nonneg fun I _ => hRnn I)
      (Finset.sum_nonneg fun F _ => hBnn F)
    have hdual_eq : dualCost jR jB mR mB =
        ∑ I ∈ Rrows, ((jR I - 1 : ℕ) : ℝ) * mR I + ∑ F ∈ Brows, ((jB F - 1 : ℕ) : ℝ) * mB F := by
      unfold dualCost
      congr 1
      · symm; refine Finset.sum_subset (Finset.subset_univ Rrows) fun I _ hI => ?_
        rw [hRsupp I hI, mul_zero]
      · symm; refine Finset.sum_subset (Finset.subset_univ Brows) fun F _ hF => ?_
        rw [hBsupp F hF, mul_zero]
    have hsum_v : ∑ I ∈ Rrows, vR I * mR I + ∑ F ∈ Brows, vB F * mB F =
        dualCost jR jB mR mB + (δ / 2) * L := by
      rw [hdual_eq]
      dsimp only [vR, vB, L]
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum_v]
    by_cases hL0 : L = 0
    · have hR0 : ∀ U, mR U = 0 := fun U => by
        by_cases hU : U ∈ Rrows
        · have hle : mR U ≤ ∑ I ∈ Rrows, mR I := Finset.single_le_sum (fun I _ => hRnn I) hU
          have hnn2 : 0 ≤ ∑ F ∈ Brows, mB F := Finset.sum_nonneg fun F _ => hBnn F
          linarith [hRnn U]
        · exact hRsupp U hU
      have hB0 : ∀ U, mB U = 0 := fun U => by
        by_cases hU : U ∈ Brows
        · have hle : mB U ≤ ∑ F ∈ Brows, mB F := Finset.single_le_sum (fun F _ => hBnn F) hU
          have hnn1 : 0 ≤ ∑ I ∈ Rrows, mR I := Finset.sum_nonneg fun I _ => hRnn I
          linarith [hBnn U]
        · exact hBsupp U hU
      have hC0 : dualCost jR jB mR mB = 0 := by simp [dualCost, hR0, hB0]
      have hres_nn : 0 ≤ treeReserve D mR mB := by
        rcases (treeReserve_eq_sub_min hconn mR mB).2 with ⟨T, _, hEq⟩
        rw [← hEq]
        have hcomp : totalWeight D mR mB - ∑ e ∈ T, edgeWeight D mR mB e =
            ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e := by
          unfold totalWeight
          have hsplit : ∑ e ∈ Finset.univ \ T, edgeWeight D mR mB e +
              ∑ e ∈ T, edgeWeight D mR mB e = ∑ e : E, edgeWeight D mR mB e := by
            rw [← Finset.sum_union disjoint_sdiff_self_left,
                Finset.sdiff_union_of_subset (Finset.subset_univ T)]
          linarith
        rw [hcomp]
        exact Finset.sum_nonneg fun e _ => edgeWeight_nonneg D hRnn e
      rw [hC0, hL0]; linarith
    · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      let nR : Finset V → ℝ := fun U => L⁻¹ * mR U
      let nB : Finset V → ℝ := fun U => L⁻¹ * mB U
      have hn_mem : (nR, nB) ∈ Simplex := by
        refine ⟨fun U => mul_nonneg (inv_nonneg.mpr hL_nn) (hRnn U),
          fun U hU => by simp [nR, hRsupp U hU],
          fun U => mul_nonneg (inv_nonneg.mpr hL_nn) (hBnn U),
          fun U hU => by simp [nB, hBsupp U hU], ?_⟩
        dsimp only [nR, nB]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
        exact inv_mul_cancel₀ hL0
      have hgap_ge : δ ≤ gap (nR, nB) := hmin hn_mem
      have hgap_eq : gap (nR, nB) = L⁻¹ * (treeReserve D mR mB - dualCost jR jB mR mB) := by
        dsimp only [gap, nR, nB]
        rw [treeReserve_smul hconn (inv_nonneg.mpr hL_nn), dualCost_smul]
        ring
      rw [hgap_eq] at hgap_ge
      have hmul := mul_le_mul_of_nonneg_left hgap_ge hL_nn
      rw [← mul_assoc, mul_inv_cancel₀ hL0, one_mul] at hmul
      nlinarith
  rcases lem_reserve_nonstrict_sep hconn Rrows Brows vR vB hdual with ⟨p, a, b, hp, hab, hR, hB⟩
  exact ⟨p, a, b, hp, hab,
    fun I hI => lt_of_lt_of_le (by dsimp only [vR]; linarith) (hR I hI),
    fun F hF => lt_of_lt_of_le (by dsimp only [vB]; linarith) (hB F hF)⟩

end Separation

/-! ### Lemma 4.2: Truncated supermodular uncrossing -/

section Uncrossing

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Decreasing supermodular demand function vanishing on the full vertex set. -/
def IsDecreasingSupermodular (j : Finset V → ℕ) : Prop :=
  (∀ A B : Finset V, A ⊆ B → j B ≤ j A) ∧
  (∀ A B : Finset V, j A + j B ≤ j (A ∩ B) + j (A ∪ B)) ∧
  j Finset.univ = 0

/-- Missing-root-set demand `j(U) = |{i : Disjoint U (A i)}|`. -/
def countMissing {k : ℕ} (A : Fin k → Finset V) (U : Finset V) : ℕ :=
  (Finset.univ.filter fun i : Fin k => Disjoint U (A i)).card

omit [Fintype V] in
lemma countMissing_decreasingSupermodular_of_nonempty {k : ℕ} (A : Fin k → Finset V)
    (_hne : ∀ i, (A i).Nonempty) :
    (∀ X Y : Finset V, X ⊆ Y → countMissing A Y ≤ countMissing A X) ∧
    (∀ X Y : Finset V, countMissing A X + countMissing A Y ≤
      countMissing A (X ∩ Y) + countMissing A (X ∪ Y)) := by
  constructor
  · intro X Y hXY
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, Disjoint.mono_left hXY hi.2⟩
  · intro X Y
    unfold countMissing
    have hcard : ∀ S : Finset V,
        (Finset.univ.filter fun i : Fin k => Disjoint S (A i)).card =
        ∑ i : Fin k, if Disjoint S (A i) then 1 else 0 := by
      intro S; rw [Finset.sum_boole]; simp
    rw [hcard X, hcard Y, hcard (X ∩ Y), hcard (X ∪ Y),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hX : Disjoint X (A i) <;> by_cases hY : Disjoint Y (A i)
    · have hi : Disjoint (X ∩ Y) (A i) := Disjoint.mono_left Finset.inter_subset_left hX
      have hu : Disjoint (X ∪ Y) (A i) := Finset.disjoint_union_left.mpr ⟨hX, hY⟩
      simp [hX, hY, hi, hu]
    · have hi : Disjoint (X ∩ Y) (A i) := Disjoint.mono_left Finset.inter_subset_left hX
      simp only [hX, hY, hi, ↓reduceIte]; split_ifs <;> omega
    · have hi : Disjoint (X ∩ Y) (A i) := Disjoint.mono_left Finset.inter_subset_right hY
      simp only [hX, hY, hi, ↓reduceIte]; split_ifs <;> omega
    · simp only [hX, hY, ↓reduceIte]; split_ifs <;> omega

lemma countMissing_isDecreasingSupermodular {k : ℕ} (A : Fin k → Finset V)
    (hne : ∀ i, (A i).Nonempty) : IsDecreasingSupermodular (countMissing A) := by
  refine ⟨(countMissing_decreasingSupermodular_of_nonempty A hne).1,
    (countMissing_decreasingSupermodular_of_nonempty A hne).2, ?_⟩
  unfold countMissing
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hdisj
  rcases hne i with ⟨v, hv⟩
  exact Finset.disjoint_left.mp hdisj (Finset.mem_univ v) hv

/-- Four-case truncated supermodularity of `f(n) = max(n - 1, 0)` (i.e. `n - 1` in `ℕ`). -/
lemma truncated_supermodular {p₁ p₂ i u : ℕ}
    (hi₁ : p₁ ≤ i) (hi₂ : p₂ ≤ i) (hu₁ : u ≤ p₁) (hu₂ : u ≤ p₂)
    (hsum : p₁ + p₂ ≤ i + u) :
    (p₁ - 1) + (p₂ - 1) ≤ (i - 1) + (u - 1) := by
  omega

/-- Every 2-edge-connected digraph admits a spanning tree avoiding any prescribed arc `e`. -/
lemma exists_spanningTree_not_mem_of_two_ec [Nonempty V] {D : Digraph V E}
    (h2ec : D.IsEdgeConnected 2) (e : E) :
    ∃ T : Finset E, D.IsSpanningTree T ∧ e ∉ T := by
  have hconn : D.IsWeaklyConnected (Finset.univ.erase e) := by
    rw [D.isWeaklyConnected_iff_cut_inter_nonempty]
    intro S hS
    have h2 : 2 ≤ (D.cut S).card := h2ec S hS
    have hsub : D.cut S \ {e} ⊆ D.cut S ∩ Finset.univ.erase e := by
      intro a ha
      rw [Finset.mem_sdiff, Finset.mem_singleton] at ha
      exact Finset.mem_inter.mpr ⟨ha.1, Finset.mem_erase.mpr ⟨ha.2, Finset.mem_univ _⟩⟩
    have hpos : 0 < (D.cut S \ {e}).card := by
      have := Finset.card_sdiff_add_card_inter (D.cut S) {e}
      have hle : (D.cut S ∩ {e}).card ≤ 1 := by
        calc (D.cut S ∩ {e}).card ≤ ({e} : Finset E).card := Finset.card_le_card Finset.inter_subset_right
          _ = 1 := Finset.card_singleton e
      omega
    exact (Finset.card_pos.mp hpos).mono hsub
  rcases exists_spanningTree_of_weaklyConnected hconn with ⟨T, hTsub, hT⟩
  exact ⟨T, hT, fun heT => (Finset.mem_erase.mp (hTsub heT)).1 rfl⟩

/-- Lemma 4.2 (Laminar reduction via truncated supermodular uncrossing):
on a 2-edge-connected digraph `D` with decreasing supermodular demands `(jR, jB)`, to prove
`dualCost < treeReserve` for all nonzero nonnegative masses on retained rows (`j ≥ 1`),
it suffices to prove it for all nonzero nonnegative masses supported exclusively on positive-cost
rows (`j ≥ 2`) whose red support and blue support are separately laminar. -/
theorem lem_truncated_uncrossing [Nonempty V] {D : Digraph V E}
    (h2ec : D.IsEdgeConnected 2)
    (jR jB : Finset V → ℕ)
    (hjR : IsDecreasingSupermodular jR) (hjB : IsDecreasingSupermodular jB)
    (hlaminar : ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, 0 < mR U → D.IsIdealShore U ∧ 2 ≤ jR U) →
      (∀ U, 0 ≤ mB U) → (∀ U, 0 < mB U → D.IsFilterShore U ∧ 2 ≤ jB U) →
      IsLaminar (Finset.univ.filter fun U => 0 < mR U) →
      IsLaminar (Finset.univ.filter fun U => 0 < mB U) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost jR jB mR mB < treeReserve D mR mB) :
    ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, 0 < mR U → D.IsIdealShore U ∧ 1 ≤ jR U) →
      (∀ U, 0 ≤ mB U) → (∀ U, 0 < mB U → D.IsFilterShore U ∧ 1 ≤ jB U) →
      (∃ U, 0 < mR U) ∨ (∃ U, 0 < mB U) →
      dualCost jR jB mR mB < treeReserve D mR mB := by
  classical
  have hconn : D.IsWeaklyConnectedGraph := isWeaklyConnected_of_edgeConnected (by omega) h2ec
  intro mR mB hRnn hRsupp hBnn hBsupp hnz
  -- Case 1: `dualCost jR jB mR mB = 0`.
  have hC_nn : 0 ≤ dualCost jR jB mR mB :=
    add_nonneg
      (Finset.sum_nonneg fun I _ => mul_nonneg (Nat.cast_nonneg _) (hRnn I))
      (Finset.sum_nonneg fun F _ => mul_nonneg (Nat.cast_nonneg _) (hBnn F))
  by_cases hC0 : dualCost jR jB mR mB = 0
  · rw [hC0]
    -- Some active shore has a boundary edge `e` with `edgeWeight D mR mB e > 0`.
    have hex_e : ∃ e : E, 0 < edgeWeight D mR mB e := by
      rcases hnz with ⟨I, hIpos⟩ | ⟨F, hFpos⟩
      · have hI := (hRsupp I hIpos).1
        have hcut_pos : 0 < (D.cut I).card := lt_of_lt_of_le (by omega) (h2ec I hI.1)
        rw [D.cut_eq_outArcs_of_inDeg_zero hI.2] at hcut_pos
        rcases Finset.card_pos.mp hcut_pos with ⟨e, he⟩
        refine ⟨e, lt_of_lt_of_le ?_ (le_max_left _ _)⟩
        unfold redLoad
        have hle : (if e ∈ D.outArcs I then mR I else 0) ≤
            ∑ U : Finset V, if e ∈ D.outArcs U then mR U else 0 :=
          Finset.single_le_sum (f := fun U : Finset V => if e ∈ D.outArcs U then mR U else 0)
            (fun U _ => by split_ifs; exact hRnn U; exact le_refl 0)
            (Finset.mem_univ I)
        simp only [he, ↓reduceIte] at hle
        linarith
      · have hF := (hBsupp F hFpos).1
        have hcut_pos : 0 < (D.cut F).card := lt_of_lt_of_le (by omega) (h2ec F hF.1)
        rw [D.cut_eq_inArcs_of_outDeg_zero hF.2] at hcut_pos
        rcases Finset.card_pos.mp hcut_pos with ⟨e, he⟩
        refine ⟨e, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
        unfold blueLoad
        have hle : (if e ∈ D.inArcs F then mB F else 0) ≤
            ∑ U : Finset V, if e ∈ D.inArcs U then mB U else 0 :=
          Finset.single_le_sum (f := fun U : Finset V => if e ∈ D.inArcs U then mB U else 0)
            (fun U _ => by split_ifs; exact hBnn U; exact le_refl 0)
            (Finset.mem_univ F)
        simp only [he, ↓reduceIte] at hle
        linarith
    rcases hex_e with ⟨e, he_pos⟩
    rcases exists_spanningTree_not_mem_of_two_ec h2ec e with ⟨T, hT, heT⟩
    have hge := (treeReserve_eq_sub_min hconn mR mB).1 T hT
    have hcomp : totalWeight D mR mB - ∑ a ∈ T, edgeWeight D mR mB a =
        ∑ a ∈ Finset.univ \ T, edgeWeight D mR mB a := by
      unfold totalWeight
      have hsplit : ∑ a ∈ Finset.univ \ T, edgeWeight D mR mB a +
          ∑ a ∈ T, edgeWeight D mR mB a = ∑ a : E, edgeWeight D mR mB a := by
        rw [← Finset.sum_union disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset (Finset.subset_univ T)]
      linarith
    rw [hcomp] at hge
    have he_le : edgeWeight D mR mB e ≤ ∑ a ∈ Finset.univ \ T, edgeWeight D mR mB a :=
      Finset.single_le_sum (fun a _ => edgeWeight_nonneg D hRnn a)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heT⟩)
    linarith
  -- Case 2: `dualCost jR jB mR mB > 0`.
  have hC_pos : 0 < dualCost jR jB mR mB := lt_of_le_of_ne hC_nn (Ne.symm hC0)
  let MR : ℝ := ∑ I : Finset V, mR I
  let MB : ℝ := ∑ F : Finset V, mB F
  let Ω : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
    {n | (∀ U, 0 ≤ n.1 U) ∧ (∀ U, 0 ≤ n.2 U) ∧
      (∀ I, ¬ (I.Nonempty ∧ D.inDeg I = 0) → n.1 I = 0) ∧
      (∀ F, ¬ (F.Nonempty ∧ D.outDeg F = 0) → n.2 F = 0) ∧
      ∑ I : Finset V, n.1 I = MR ∧ ∑ F : Finset V, n.2 F = MB ∧
      (∀ e : E, redLoad D n.1 e = redLoad D mR e ∧ blueLoad D n.2 e = blueLoad D mB e)}
  have hm_mem : (mR, mB) ∈ Ω := by
    refine ⟨hRnn, hBnn, ?_, ?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    · intro I hnot
      by_contra hne0
      have hpos : 0 < mR I := lt_of_le_of_ne (hRnn I) (Ne.symm hne0)
      have hI := (hRsupp I hpos).1
      exact hnot ⟨hI.1.1, hI.2⟩
    · intro F hnot
      by_contra hne0
      have hpos : 0 < mB F := lt_of_le_of_ne (hBnn F) (Ne.symm hne0)
      have hF := (hBsupp F hpos).1
      exact hnot ⟨hF.1.1, hF.2⟩
  have hΩ_comp : IsCompact Ω := by
    let Box : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
      (Set.pi Set.univ fun _ : Finset V => Set.Icc (0 : ℝ) MR) ×ˢ
      (Set.pi Set.univ fun _ : Finset V => Set.Icc (0 : ℝ) MB)
    have hBox : IsCompact Box :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hsub : Ω ⊆ Box := by
      intro n hn
      refine ⟨fun I _ => ⟨hn.1 I, ?_⟩, fun F _ => ⟨hn.2.1 F, ?_⟩⟩
      · rw [← hn.2.2.2.2.1]
        exact Finset.single_le_sum (fun U _ => hn.1 U) (Finset.mem_univ I)
      · rw [← hn.2.2.2.2.2.1]
        exact Finset.single_le_sum (fun U _ => hn.2.1 U) (Finset.mem_univ F)
    have hcl : IsClosed Ω := by
      have h1 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) | ∀ U, 0 ≤ n.1 U} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun U =>
          isClosed_le (continuous_const (X := (Finset V → ℝ) × (Finset V → ℝ)))
            ((continuous_apply U).comp continuous_fst)
      have h2 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) | ∀ U, 0 ≤ n.2 U} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun U =>
          isClosed_le (continuous_const (X := (Finset V → ℝ) × (Finset V → ℝ)))
            ((continuous_apply U).comp continuous_snd)
      have h3 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) |
          ∀ I, ¬ (I.Nonempty ∧ D.inDeg I = 0) → n.1 I = 0} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun I =>
          isClosed_iInter fun _ => isClosed_eq ((continuous_apply I).comp continuous_fst) continuous_const
      have h4 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) |
          ∀ F, ¬ (F.Nonempty ∧ D.outDeg F = 0) → n.2 F = 0} := by
        simpa [Set.ofPred_forall] using isClosed_iInter fun F =>
          isClosed_iInter fun _ => isClosed_eq ((continuous_apply F).comp continuous_snd) continuous_const
      have h5 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) | ∑ I : Finset V, n.1 I = MR} :=
        isClosed_eq (continuous_finset_sum_real _ _ fun I _ => (continuous_apply I).comp continuous_fst)
          continuous_const
      have h6 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) | ∑ F : Finset V, n.2 F = MB} :=
        isClosed_eq (continuous_finset_sum_real _ _ fun F _ => (continuous_apply F).comp continuous_snd)
          continuous_const
      have h7 : IsClosed {n : (Finset V → ℝ) × (Finset V → ℝ) |
          ∀ e : E, redLoad D n.1 e = redLoad D mR e ∧ blueLoad D n.2 e = blueLoad D mB e} := by
        simpa [Set.ofPred_forall, Set.ofPred_and] using isClosed_iInter fun e =>
          (isClosed_eq (continuous_redLoad D e) continuous_const).inter
            (isClosed_eq (continuous_blueLoad D e) continuous_const)
      exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))
    exact hBox.of_isClosed_subset hcl hsub
  -- Step 1: maximize `dualCost` on `Ω`.
  rcases hΩ_comp.exists_isMaxOn ⟨(mR, mB), hm_mem⟩ (continuous_dualCost jR jB).continuousOn with
    ⟨n₀, hn₀_mem, hn₀_max⟩
  let cmax : ℝ := dualCost jR jB n₀.1 n₀.2
  have hcmax_ge : dualCost jR jB mR mB ≤ cmax := hn₀_max hm_mem
  -- Step 2: among maximizers of `dualCost`, maximize `Φ(n) = ∑ nR I |I|^2 + ∑ nB F |F|^2`.
  let Ωopt : Set ((Finset V → ℝ) × (Finset V → ℝ)) :=
    {n ∈ Ω | dualCost jR jB n.1 n.2 = cmax}
  have hΩopt_comp : IsCompact Ωopt :=
    hΩ_comp.inter_right (isClosed_eq (continuous_dualCost jR jB) continuous_const)
  let Φ : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ := fun n =>
    ∑ I : Finset V, n.1 I * ((I.card : ℝ) ^ 2) + ∑ F : Finset V, n.2 F * ((F.card : ℝ) ^ 2)
  have hΦ_cont : Continuous Φ :=
    (continuous_finset_sum_real _ _ fun I _ => ((continuous_apply I).comp continuous_fst).mul continuous_const).add
      (continuous_finset_sum_real _ _ fun F _ => ((continuous_apply F).comp continuous_snd).mul continuous_const)
  rcases hΩopt_comp.exists_isMaxOn ⟨n₀, hn₀_mem, rfl⟩ hΦ_cont.continuousOn with
    ⟨nstar, ⟨hnstar_mem, hnstar_cost⟩, hnstar_max⟩
  -- Helper for uncrossing algebraic identity on `|U ∩ U'|^2 + |U ∪ U'|^2 - |U|^2 - |U'|^2`.
  have hsq_strict : ∀ A B : Finset V, ¬ A ⊆ B → ¬ B ⊆ A →
      ((A.card : ℝ) ^ 2 + (B.card : ℝ) ^ 2) <
      (((A ∩ B).card : ℝ) ^ 2 + ((A ∪ B).card : ℝ) ^ 2) := by
    intro A B hAB hBA
    have h1 : 0 < (A \ B).card := Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp (by rw [Ne, Finset.sdiff_eq_empty_iff_subset]; exact hAB))
    have h2 : 0 < (B \ A).card := Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp (by rw [Ne, Finset.sdiff_eq_empty_iff_subset]; exact hBA))
    have hA_eq : A.card = (A ∩ B).card + (A \ B).card := by
      have := Finset.card_sdiff_add_card_inter A B; omega
    have hB_eq : B.card = (A ∩ B).card + (B \ A).card := by
      have := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at this; omega
    have hU_eq : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
    have h1r : (0 : ℝ) < ((A \ B).card : ℝ) := by exact_mod_cast h1
    have h2r : (0 : ℝ) < ((B \ A).card : ℝ) := by exact_mod_cast h2
    have hAr : (A.card : ℝ) = ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) := by exact_mod_cast hA_eq
    have hBr : (B.card : ℝ) = ((A ∩ B).card : ℝ) + ((B \ A).card : ℝ) := by exact_mod_cast hB_eq
    have hUr : ((A ∪ B).card : ℝ) + ((A ∩ B).card : ℝ) = (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hU_eq
    nlinarith
  -- Prove red support of `nstar` is laminar.
  have hlamR : IsLaminar (Finset.univ.filter fun I => 0 < nstar.1 I) := by
    intro A hA B hB hABne
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAB, hBA⟩
    have hApos : 0 < nstar.1 A := (Finset.mem_filter.mp hA).2
    have hBpos : 0 < nstar.1 B := (Finset.mem_filter.mp hB).2
    have hAok : A.Nonempty ∧ D.inDeg A = 0 := by
      by_contra h; exact (ne_of_gt hApos) (hnstar_mem.2.2.1 A h)
    have hBok : B.Nonempty ∧ D.inDeg B = 0 := by
      by_contra h; exact (ne_of_gt hBpos) (hnstar_mem.2.2.1 B h)
    let α : ℝ := min (nstar.1 A) (nstar.1 B)
    have hα_pos : 0 < α := lt_min hApos hBpos
    have hAB_ne : A ≠ B := fun h => hAB (h ▸ Finset.Subset.refl _)
    have hAi_ne_A : A ∩ B ≠ A := fun h => hAB (Finset.inter_eq_left.mp h)
    have hAi_ne_B : A ∩ B ≠ B := fun h => hBA (Finset.inter_eq_right.mp h)
    have hAu_ne_A : A ∪ B ≠ A := fun h => hBA (Finset.union_eq_left.mp h)
    have hAu_ne_B : A ∪ B ≠ B := fun h => hAB (Finset.union_eq_right.mp h)
    let δf : Finset V → ℝ := fun U =>
      (if U = A ∩ B then α else 0) + (if U = A ∪ B then α else 0) -
      (if U = A then α else 0) - (if U = B then α else 0)
    let nR' : Finset V → ℝ := fun U => nstar.1 U + δf U
    have hsum_δf : ∀ g : Finset V → ℝ, ∑ U : Finset V, g U * δf U =
        α * (g (A ∩ B) + g (A ∪ B) - g A - g B) := by
      intro g
      dsimp only [δf]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hnR'_mem : (nR', nstar.2) ∈ Ω := by
      refine ⟨?_, hnstar_mem.2.1, ?_, hnstar_mem.2.2.2.1, ?_, hnstar_mem.2.2.2.2.2.1, ?_⟩
      · intro U
        dsimp only [nR', δf]
        by_cases h1 : U = A
        · subst h1; simp only [hAi_ne_A.symm, hAu_ne_A.symm, hAB_ne, ↓reduceIte]
          linarith [min_le_left (nstar.1 U) (nstar.1 B)]
        · by_cases h2 : U = B
          · subst h2; simp only [hAi_ne_B.symm, hAu_ne_B.symm, hAB_ne.symm, ↓reduceIte]
            linarith [min_le_right (nstar.1 A) (nstar.1 U)]
          · simp only [h1, h2, ↓reduceIte]
            have hnn1 : 0 ≤ if U = A ∩ B then α else 0 := by split_ifs <;> linarith
            have hnn2 : 0 ≤ if U = A ∪ B then α else 0 := by split_ifs <;> linarith
            linarith [hnstar_mem.1 U]
      · intro I hnotI
        have hI0 := hnstar_mem.2.2.1 I hnotI
        have hI_ne_A : I ≠ A := fun h => hnotI (h ▸ hAok)
        have hI_ne_B : I ≠ B := fun h => hnotI (h ▸ hBok)
        have hI_ne_i : I ≠ A ∩ B := fun h =>
          hnotI (h ▸ ⟨hABne, Digraph.inDeg_inter_eq_zero hAok.2 hBok.2⟩)
        have hI_ne_u : I ≠ A ∪ B := fun h =>
          hnotI (h ▸ ⟨hAok.1.mono Finset.subset_union_left, Digraph.inDeg_union_eq_zero hAok.2 hBok.2⟩)
        simp [nR', δf, hI0, hI_ne_A, hI_ne_B, hI_ne_i, hI_ne_u]
      · dsimp only [nR']
        rw [Finset.sum_add_distrib, hnstar_mem.2.2.2.2.1]
        have h := hsum_δf (fun _ => 1)
        simp only [one_mul] at h
        rw [h]; ring
      · intro e
        refine ⟨?_, (hnstar_mem.2.2.2.2.2.2 e).2⟩
        rw [← (hnstar_mem.2.2.2.2.2.2 e).1]
        unfold redLoad
        have hsplit : ∑ U : Finset V, (if e ∈ D.outArcs U then nR' U else 0) =
            ∑ U : Finset V, (if e ∈ D.outArcs U then nstar.1 U else 0) +
            ∑ U : Finset V, (if e ∈ D.outArcs U then (1 : ℝ) else 0) * δf U := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun U _ => by dsimp only [nR']; split_ifs <;> ring
        rw [hsplit, hsum_δf]
        have hmod := Digraph.outArcs_indicator_modular_of_inDeg_zero hAok.2 hBok.2 e
        have hmodr : (if e ∈ D.outArcs A then (1 : ℝ) else 0) +
            (if e ∈ D.outArcs B then (1 : ℝ) else 0) =
            (if e ∈ D.outArcs (A ∩ B) then (1 : ℝ) else 0) +
            (if e ∈ D.outArcs (A ∪ B) then (1 : ℝ) else 0) := by
          exact_mod_cast hmod
        nlinarith
    have hcost_ge : dualCost jR jB nstar.1 nstar.2 ≤ dualCost jR jB nR' nstar.2 := by
      unfold dualCost
      have hsplit : ∑ I : Finset V, ((jR I - 1 : ℕ) : ℝ) * nR' I =
          ∑ I : Finset V, ((jR I - 1 : ℕ) : ℝ) * nstar.1 I +
          ∑ I : Finset V, ((jR I - 1 : ℕ) : ℝ) * δf I := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => by dsimp only [nR']; ring
      rw [hsplit, hsum_δf]
      have htr : (jR A - 1) + (jR B - 1) ≤ (jR (A ∩ B) - 1) + (jR (A ∪ B) - 1) :=
        truncated_supermodular
          (hjR.1 _ _ Finset.inter_subset_left) (hjR.1 _ _ Finset.inter_subset_right)
          (hjR.1 _ _ Finset.subset_union_left) (hjR.1 _ _ Finset.subset_union_right)
          (hjR.2.1 A B)
      have htrr : ((jR A - 1 : ℕ) : ℝ) + ((jR B - 1 : ℕ) : ℝ) ≤
          ((jR (A ∩ B) - 1 : ℕ) : ℝ) + ((jR (A ∪ B) - 1 : ℕ) : ℝ) := by exact_mod_cast htr
      nlinarith
    have hcost_eq : dualCost jR jB nR' nstar.2 = cmax :=
      le_antisymm (hn₀_max hnR'_mem) (hnstar_cost ▸ hcost_ge)
    have hΦ_gt : Φ nstar < Φ (nR', nstar.2) := by
      dsimp only [Φ]
      have hsplit : ∑ I : Finset V, nR' I * ((I.card : ℝ) ^ 2) =
          ∑ I : Finset V, nstar.1 I * ((I.card : ℝ) ^ 2) +
          ∑ I : Finset V, ((I.card : ℝ) ^ 2) * δf I := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => by dsimp only [nR']; ring
      rw [hsplit, hsum_δf]
      have hsq := hsq_strict A B hAB hBA
      nlinarith
    exact not_lt_of_ge (hnstar_max ⟨hnR'_mem, hcost_eq⟩) hΦ_gt
  -- Prove blue support of `nstar` is laminar (symmetric!).
  have hlamB : IsLaminar (Finset.univ.filter fun F => 0 < nstar.2 F) := by
    intro A hA B hB hABne
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hAB, hBA⟩
    have hApos : 0 < nstar.2 A := (Finset.mem_filter.mp hA).2
    have hBpos : 0 < nstar.2 B := (Finset.mem_filter.mp hB).2
    have hAok : A.Nonempty ∧ D.outDeg A = 0 := by
      by_contra h; exact (ne_of_gt hApos) (hnstar_mem.2.2.2.1 A h)
    have hBok : B.Nonempty ∧ D.outDeg B = 0 := by
      by_contra h; exact (ne_of_gt hBpos) (hnstar_mem.2.2.2.1 B h)
    let α : ℝ := min (nstar.2 A) (nstar.2 B)
    have hα_pos : 0 < α := lt_min hApos hBpos
    have hAB_ne : A ≠ B := fun h => hAB (h ▸ Finset.Subset.refl _)
    have hAi_ne_A : A ∩ B ≠ A := fun h => hAB (Finset.inter_eq_left.mp h)
    have hAi_ne_B : A ∩ B ≠ B := fun h => hBA (Finset.inter_eq_right.mp h)
    have hAu_ne_A : A ∪ B ≠ A := fun h => hBA (Finset.union_eq_left.mp h)
    have hAu_ne_B : A ∪ B ≠ B := fun h => hAB (Finset.union_eq_right.mp h)
    let δf : Finset V → ℝ := fun U =>
      (if U = A ∩ B then α else 0) + (if U = A ∪ B then α else 0) -
      (if U = A then α else 0) - (if U = B then α else 0)
    let nB' : Finset V → ℝ := fun U => nstar.2 U + δf U
    have hsum_δf : ∀ g : Finset V → ℝ, ∑ U : Finset V, g U * δf U =
        α * (g (A ∩ B) + g (A ∪ B) - g A - g B) := by
      intro g
      dsimp only [δf]
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hnB'_mem : (nstar.1, nB') ∈ Ω := by
      refine ⟨hnstar_mem.1, ?_, hnstar_mem.2.2.1, ?_, hnstar_mem.2.2.2.2.1, ?_, ?_⟩
      · intro U
        dsimp only [nB', δf]
        by_cases h1 : U = A
        · subst h1; simp only [hAi_ne_A.symm, hAu_ne_A.symm, hAB_ne, ↓reduceIte]
          linarith [min_le_left (nstar.2 U) (nstar.2 B)]
        · by_cases h2 : U = B
          · subst h2; simp only [hAi_ne_B.symm, hAu_ne_B.symm, hAB_ne.symm, ↓reduceIte]
            linarith [min_le_right (nstar.2 A) (nstar.2 U)]
          · simp only [h1, h2, ↓reduceIte]
            have hnn1 : 0 ≤ if U = A ∩ B then α else 0 := by split_ifs <;> linarith
            have hnn2 : 0 ≤ if U = A ∪ B then α else 0 := by split_ifs <;> linarith
            linarith [hnstar_mem.2.1 U]
      · intro F hnotF
        have hF0 := hnstar_mem.2.2.2.1 F hnotF
        have hF_ne_A : F ≠ A := fun h => hnotF (h ▸ hAok)
        have hF_ne_B : F ≠ B := fun h => hnotF (h ▸ hBok)
        have hF_ne_i : F ≠ A ∩ B := fun h =>
          hnotF (h ▸ ⟨hABne, Digraph.outDeg_inter_eq_zero hAok.2 hBok.2⟩)
        have hF_ne_u : F ≠ A ∪ B := fun h =>
          hnotF (h ▸ ⟨hAok.1.mono Finset.subset_union_left, Digraph.outDeg_union_eq_zero hAok.2 hBok.2⟩)
        simp [nB', δf, hF0, hF_ne_A, hF_ne_B, hF_ne_i, hF_ne_u]
      · dsimp only [nB']
        rw [Finset.sum_add_distrib, hnstar_mem.2.2.2.2.2.1]
        have h := hsum_δf (fun _ => 1)
        simp only [one_mul] at h
        rw [h]; ring
      · intro e
        refine ⟨(hnstar_mem.2.2.2.2.2.2 e).1, ?_⟩
        rw [← (hnstar_mem.2.2.2.2.2.2 e).2]
        unfold blueLoad
        have hsplit : ∑ U : Finset V, (if e ∈ D.inArcs U then nB' U else 0) =
            ∑ U : Finset V, (if e ∈ D.inArcs U then nstar.2 U else 0) +
            ∑ U : Finset V, (if e ∈ D.inArcs U then (1 : ℝ) else 0) * δf U := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun U _ => by dsimp only [nB']; split_ifs <;> ring
        rw [hsplit, hsum_δf]
        have hmod := Digraph.inArcs_indicator_modular_of_outDeg_zero hAok.2 hBok.2 e
        have hmodr : (if e ∈ D.inArcs A then (1 : ℝ) else 0) +
            (if e ∈ D.inArcs B then (1 : ℝ) else 0) =
            (if e ∈ D.inArcs (A ∩ B) then (1 : ℝ) else 0) +
            (if e ∈ D.inArcs (A ∪ B) then (1 : ℝ) else 0) := by
          exact_mod_cast hmod
        nlinarith
    have hcost_ge : dualCost jR jB nstar.1 nstar.2 ≤ dualCost jR jB nstar.1 nB' := by
      unfold dualCost
      have hsplit : ∑ F : Finset V, ((jB F - 1 : ℕ) : ℝ) * nB' F =
          ∑ F : Finset V, ((jB F - 1 : ℕ) : ℝ) * nstar.2 F +
          ∑ F : Finset V, ((jB F - 1 : ℕ) : ℝ) * δf F := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun F _ => by dsimp only [nB']; ring
      rw [hsplit, hsum_δf]
      have htr : (jB A - 1) + (jB B - 1) ≤ (jB (A ∩ B) - 1) + (jB (A ∪ B) - 1) :=
        truncated_supermodular
          (hjB.1 _ _ Finset.inter_subset_left) (hjB.1 _ _ Finset.inter_subset_right)
          (hjB.1 _ _ Finset.subset_union_left) (hjB.1 _ _ Finset.subset_union_right)
          (hjB.2.1 A B)
      have htrr : ((jB A - 1 : ℕ) : ℝ) + ((jB B - 1 : ℕ) : ℝ) ≤
          ((jB (A ∩ B) - 1 : ℕ) : ℝ) + ((jB (A ∪ B) - 1 : ℕ) : ℝ) := by exact_mod_cast htr
      nlinarith
    have hcost_eq : dualCost jR jB nstar.1 nB' = cmax :=
      le_antisymm (hn₀_max hnB'_mem) (hnstar_cost ▸ hcost_ge)
    have hΦ_gt : Φ nstar < Φ (nstar.1, nB') := by
      dsimp only [Φ]
      have hsplit : ∑ F : Finset V, nB' F * ((F.card : ℝ) ^ 2) =
          ∑ F : Finset V, nstar.2 F * ((F.card : ℝ) ^ 2) +
          ∑ F : Finset V, ((F.card : ℝ) ^ 2) * δf F := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun F _ => by dsimp only [nB']; ring
      rw [hsplit, hsum_δf]
      have hsq := hsq_strict A B hAB hBA
      nlinarith
    exact not_lt_of_ge (hnstar_max ⟨hnB'_mem, hcost_eq⟩) hΦ_gt
  -- Step 3: delete all rows with `j ≤ 1` (including `Finset.univ`).
  let pR : Finset V → ℝ := fun I => if 2 ≤ jR I then nstar.1 I else 0
  let pB : Finset V → ℝ := fun F => if 2 ≤ jB F then nstar.2 F else 0
  have hpR_nn : ∀ U, 0 ≤ pR U := fun U => by dsimp only [pR]; split_ifs; exact hnstar_mem.1 U; exact le_refl 0
  have hpB_nn : ∀ U, 0 ≤ pB U := fun U => by dsimp only [pB]; split_ifs; exact hnstar_mem.2.1 U; exact le_refl 0
  have hpR_le : ∀ U, pR U ≤ nstar.1 U := fun U => by dsimp only [pR]; split_ifs; exact le_refl _; exact hnstar_mem.1 U
  have hpB_le : ∀ U, pB U ≤ nstar.2 U := fun U => by dsimp only [pB]; split_ifs; exact le_refl _; exact hnstar_mem.2.1 U
  have hpR_supp : ∀ I, 0 < pR I → D.IsIdealShore I ∧ 2 ≤ jR I := by
    intro I hI
    dsimp only [pR] at hI
    split_ifs at hI with h2
    · have hIok : I.Nonempty ∧ D.inDeg I = 0 := by
        by_contra h; exact (ne_of_gt hI) (hnstar_mem.2.2.1 I h)
      have hne_univ : I ≠ Finset.univ := fun h => by
        rw [h, hjR.2.2] at h2; omega
      exact ⟨⟨⟨hIok.1, hne_univ⟩, hIok.2⟩, h2⟩
    · linarith
  have hpB_supp : ∀ F, 0 < pB F → D.IsFilterShore F ∧ 2 ≤ jB F := by
    intro F hF
    dsimp only [pB] at hF
    split_ifs at hF with h2
    · have hFok : F.Nonempty ∧ D.outDeg F = 0 := by
        by_contra h; exact (ne_of_gt hF) (hnstar_mem.2.2.2.1 F h)
      have hne_univ : F ≠ Finset.univ := fun h => by
        rw [h, hjB.2.2] at h2; omega
      exact ⟨⟨⟨hFok.1, hne_univ⟩, hFok.2⟩, h2⟩
    · linarith
  have hpR_lam : IsLaminar (Finset.univ.filter fun I => 0 < pR I) := by
    intro A hA B hB hne
    have hA' : A ∈ Finset.univ.filter (fun I => 0 < nstar.1 I) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hA).2 (hpR_le A)⟩
    have hB' : B ∈ Finset.univ.filter (fun I => 0 < nstar.1 I) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hB).2 (hpR_le B)⟩
    exact hlamR A hA' B hB' hne
  have hpB_lam : IsLaminar (Finset.univ.filter fun F => 0 < pB F) := by
    intro A hA B hB hne
    have hA' : A ∈ Finset.univ.filter (fun F => 0 < nstar.2 F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hA).2 (hpB_le A)⟩
    have hB' : B ∈ Finset.univ.filter (fun F => 0 < nstar.2 F) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hB).2 (hpB_le B)⟩
    exact hlamB A hA' B hB' hne
  have hcost_eq : dualCost jR jB pR pB = cmax := by
    rw [← hnstar_cost]
    unfold dualCost
    congr 1
    · refine Finset.sum_congr rfl fun I _ => ?_
      dsimp only [pR]; split_ifs with h2
      · rfl
      · have : jR I - 1 = 0 := by omega
        simp [this]
    · refine Finset.sum_congr rfl fun F _ => ?_
      dsimp only [pB]; split_ifs with h2
      · rfl
      · have : jB F - 1 = 0 := by omega
        simp [this]
  have hp_nz : (∃ U, 0 < pR U) ∨ (∃ U, 0 < pB U) := by
    by_contra h0
    push Not at h0
    have hR0 : ∀ U, pR U = 0 := fun U => le_antisymm (h0.1 U) (hpR_nn U)
    have hB0 : ∀ U, pB U = 0 := fun U => le_antisymm (h0.2 U) (hpB_nn U)
    have hC0' : dualCost jR jB pR pB = 0 := by simp [dualCost, hR0, hB0]
    linarith
  have hstrict_p := hlaminar pR pB hpR_nn hpR_supp hpB_nn hpB_supp hpR_lam hpB_lam hp_nz
  have hres_le : treeReserve D pR pB ≤ treeReserve D mR mB := by
    refine treeReserve_mono_of_edgeWeight_le hconn fun e => ?_
    have h1 := edgeWeight_mono D hpR_le hpB_le e
    have h2 : edgeWeight D nstar.1 nstar.2 e = edgeWeight D mR mB e := by
      unfold edgeWeight
      rw [(hnstar_mem.2.2.2.2.2.2 e).1, (hnstar_mem.2.2.2.2.2.2 e).2]
    linarith
  linarith

end Uncrossing

/-! ### Homogeneous `ℕ → ℝ` lifting via floor approximation -/

section HomogLift

variable {V : Type*} [DecidableEq V]

/-- Floor-scaling homogeneous lift from nonnegative integer masses to nonnegative real masses
preserving the exact support `(SR, SB)`. Used by Section 5 (Theorem 1) and Section 7 (Theorem 3). -/
theorem lift_nat_to_real_support
    (SR SB : Finset (Finset V))
    (f g : ((Finset V → ℝ) × (Finset V → ℝ)) → ℝ)
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_hom : ∀ (c : ℝ) (mR mB : Finset V → ℝ), 0 ≤ c →
      f (fun U => c * mR U, fun U => c * mB U) = c * f (mR, mB))
    (hg_hom : ∀ (c : ℝ) (mR mB : Finset V → ℝ), 0 ≤ c →
      g (fun U => c * mR U, fun U => c * mB U) = c * g (mR, mB))
    (hnat : ∀ kR kB : Finset V → ℕ,
      (∀ U, U ∉ SR → kR U = 0) → (∀ U, U ∉ SB → kB U = 0) →
      f (fun U => (kR U : ℝ), fun U => (kB U : ℝ)) ≤
      g (fun U => (kR U : ℝ), fun U => (kB U : ℝ))) :
    ∀ mR mB : Finset V → ℝ,
      (∀ U, 0 ≤ mR U) → (∀ U, U ∉ SR → mR U = 0) →
      (∀ U, 0 ≤ mB U) → (∀ U, U ∉ SB → mB U = 0) →
      f (mR, mB) ≤ g (mR, mB) := by
  intro mR mB hRnn hRsupp hBnn hBsupp
  let kR : ℕ → Finset V → ℕ := fun n U =>
    if U ∈ SR then Nat.floor (((n + 1 : ℕ) : ℝ) * mR U) else 0
  let kB : ℕ → Finset V → ℕ := fun n U =>
    if U ∈ SB then Nat.floor (((n + 1 : ℕ) : ℝ) * mB U) else 0
  let q : ℕ → (Finset V → ℝ) × (Finset V → ℝ) := fun n =>
    (fun U => (((n + 1 : ℕ) : ℝ)⁻¹) * (kR n U : ℝ),
     fun U => (((n + 1 : ℕ) : ℝ)⁻¹) * (kB n U : ℝ))
  have hle_n : ∀ n : ℕ, f (q n) ≤ g (q n) := by
    intro n
    have hinv_nn : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
    dsimp only [q]
    rw [hf_hom _ _ _ hinv_nn, hg_hom _ _ _ hinv_nn]
    refine mul_le_mul_of_nonneg_left (hnat (kR n) (kB n) ?_ ?_) hinv_nn
    · intro U hU; simp [kR, hU]
    · intro U hU; simp [kB, hU]
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hq_tendsto : Filter.Tendsto q Filter.atTop (nhds (mR, mB)) := by
    rw [Prod.tendsto_iff, tendsto_pi_nhds, tendsto_pi_nhds]
    constructor
    · intro U
      by_cases hU : U ∈ SR
      · refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        rcases (Metric.tendsto_atTop.mp hinv_tendsto) ε hε with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hfl1 : (Nat.floor (((n + 1 : ℕ) : ℝ) * mR U) : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * mR U :=
          Nat.floor_le (mul_nonneg (le_of_lt hpos) (hRnn U))
        have hfl2 : ((n + 1 : ℕ) : ℝ) * mR U <
            (Nat.floor (((n + 1 : ℕ) : ℝ) * mR U) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hdiff : |(q n).1 U - mR U| ≤ (((n + 1 : ℕ) : ℝ)⁻¹) := by
          dsimp only [q, kR]
          simp only [hU, ↓reduceIte]
          have h1 : (((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.floor (((n + 1 : ℕ) : ℝ) * mR U) : ℝ) ≤ mR U := by
            have := mul_le_mul_of_nonneg_left hfl1 (inv_nonneg.mpr (le_of_lt hpos))
            rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at this
          have h2 : mR U - (((n + 1 : ℕ) : ℝ)⁻¹) <
              (((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.floor (((n + 1 : ℕ) : ℝ) * mR U) : ℝ) := by
            have := mul_lt_mul_of_pos_left hfl2 (inv_pos.mpr hpos)
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul, mul_add, mul_one] at this
            linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))] at hlt
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hdiff hlt
      · have hconst : (fun n : ℕ => (q n).1 U) = fun _ => mR U := by
          funext n; simp [q, kR, hU, hRsupp U hU]
        rw [hconst]; exact tendsto_const_nhds
    · intro U
      by_cases hU : U ∈ SB
      · refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        rcases (Metric.tendsto_atTop.mp hinv_tendsto) ε hε with ⟨N, hN⟩
        refine ⟨N, fun n hn => ?_⟩
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hfl1 : (Nat.floor (((n + 1 : ℕ) : ℝ) * mB U) : ℝ) ≤
            ((n + 1 : ℕ) : ℝ) * mB U :=
          Nat.floor_le (mul_nonneg (le_of_lt hpos) (hBnn U))
        have hfl2 : ((n + 1 : ℕ) : ℝ) * mB U <
            (Nat.floor (((n + 1 : ℕ) : ℝ) * mB U) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hdiff : |(q n).2 U - mB U| ≤ (((n + 1 : ℕ) : ℝ)⁻¹) := by
          dsimp only [q, kB]
          simp only [hU, ↓reduceIte]
          have h1 : (((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.floor (((n + 1 : ℕ) : ℝ) * mB U) : ℝ) ≤ mB U := by
            have := mul_le_mul_of_nonneg_left hfl1 (inv_nonneg.mpr (le_of_lt hpos))
            rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul] at this
          have h2 : mB U - (((n + 1 : ℕ) : ℝ)⁻¹) <
              (((n + 1 : ℕ) : ℝ)⁻¹) * (Nat.floor (((n + 1 : ℕ) : ℝ) * mB U) : ℝ) := by
            have := mul_lt_mul_of_pos_left hfl2 (inv_pos.mpr hpos)
            rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul, mul_add, mul_one] at this
            linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hlt := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))] at hlt
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hdiff hlt
      · have hconst : (fun n : ℕ => (q n).2 U) = fun _ => mB U := by
          funext n; simp [q, kB, hU, hBsupp U hU]
        rw [hconst]; exact tendsto_const_nhds
  exact le_of_tendsto_of_tendsto (hf_cont.tendsto _ |>.comp hq_tendsto)
    (hg_cont.tendsto _ |>.comp hq_tendsto) (Filter.Eventually.of_forall hle_n)

end HomogLift

end WoodallStrictQuarter
