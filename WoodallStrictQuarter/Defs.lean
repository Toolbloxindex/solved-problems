module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace WoodallStrictQuarter

/-- A finite directed multigraph with vertex type `V` and arc type `E`.
Parallel arcs are allowed; loops belong to no cut and may be discarded via `delLoops`. -/
structure Digraph (V E : Type*) where
  tail : E → V
  head : E → V

namespace Digraph

variable {V E W : Type*}

/-- A digraph is loopless if no arc has equal tail and head. -/
def IsLoopless (D : Digraph V E) : Prop :=
  ∀ e : E, D.tail e ≠ D.head e

/-- Reverse every arc of `D`. -/
def reverse (D : Digraph V E) : Digraph V E where
  tail := D.head
  head := D.tail

@[simp] lemma reverse_reverse (D : Digraph V E) : D.reverse.reverse = D := rfl

/-- Discard all loops from `D`. -/
def delLoops (D : Digraph V E) : Digraph V {e : E // D.tail e ≠ D.head e} where
  tail e := D.tail e.1
  head e := D.head e.1

lemma delLoops_isLoopless (D : Digraph V E) : D.delLoops.IsLoopless :=
  fun e => e.2

/-- Restrict `D` to a subset of arcs `H`. -/
def subdigraph (D : Digraph V E) (H : Finset E) : Digraph V {e : E // e ∈ H} where
  tail e := D.tail e.1
  head e := D.head e.1

/-- Induced subdigraph on a vertex subset `Q`. -/
def induce (D : Digraph V E) (Q : Finset V) :
    Digraph {v : V // v ∈ Q} {e : E // D.tail e ∈ Q ∧ D.head e ∈ Q} where
  tail e := ⟨D.tail e.1, e.2.1⟩
  head e := ⟨D.head e.1, e.2.2⟩

/-- Contract vertices of `D` along a map `f : V → W` (preserving all arcs as a multigraph;
loops may subsequently be dropped with `delLoops`). -/
def contractMap (D : Digraph V E) (f : V → W) : Digraph W E where
  tail e := f (D.tail e)
  head e := f (D.head e)

/-- A shore is a nonempty proper subset of `V`. -/
def IsShore [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ

lemma isShore_iff [Fintype V] [DecidableEq V] {S : Finset V} :
    IsShore S ↔ S.Nonempty ∧ Sᶜ.Nonempty := by
  unfold IsShore
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Finset.ne_empty_iff_nonempty.mp ?_⟩
    intro hc
    apply h2
    ext v
    have hv : v ∉ Sᶜ := by simp [hc]
    simpa using hv
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    intro hc
    rw [hc, Finset.compl_univ] at h2
    exact Finset.not_nonempty_empty h2

lemma isShore_compl [Fintype V] [DecidableEq V] {S : Finset V} :
    IsShore Sᶜ ↔ IsShore S := by
  rw [isShore_iff, isShore_iff, compl_compl, and_comm]

/-- A nontrivial shore has at least 2 vertices on both sides. -/
def IsNontrivialShore [Fintype V] [DecidableEq V] (S : Finset V) : Prop :=
  2 ≤ S.card ∧ 2 ≤ Sᶜ.card

lemma IsNontrivialShore.isShore [Fintype V] [DecidableEq V] {S : Finset V}
    (h : IsNontrivialShore S) : IsShore S := by
  rw [isShore_iff]
  exact ⟨Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h.1),
         Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide) h.2)⟩

lemma isNontrivialShore_compl [Fintype V] [DecidableEq V] {S : Finset V} :
    IsNontrivialShore Sᶜ ↔ IsNontrivialShore S := by
  unfold IsNontrivialShore
  rw [compl_compl, and_comm]

section BasicArcs

variable [DecidableEq V] [Fintype E]

/-- Arcs leaving `S`. -/
def outArcs (D : Digraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => D.tail e ∈ S ∧ D.head e ∉ S)

/-- Arcs entering `S`. -/
def inArcs (D : Digraph V E) (S : Finset V) : Finset E :=
  Finset.univ.filter (fun e => D.tail e ∉ S ∧ D.head e ∈ S)

/-- Number of arcs leaving `S`, denoted `d^+(S)`. -/
def outDeg (D : Digraph V E) (S : Finset V) : ℕ :=
  (D.outArcs S).card

/-- Number of arcs entering `S`, denoted `d^-(S)`. -/
def inDeg (D : Digraph V E) (S : Finset V) : ℕ :=
  (D.inArcs S).card

@[simp] lemma mem_outArcs {D : Digraph V E} {S : Finset V} {e : E} :
    e ∈ D.outArcs S ↔ D.tail e ∈ S ∧ D.head e ∉ S := by
  simp [outArcs]

@[simp] lemma mem_inArcs {D : Digraph V E} {S : Finset V} {e : E} :
    e ∈ D.inArcs S ↔ D.tail e ∉ S ∧ D.head e ∈ S := by
  simp [inArcs]

lemma disjoint_outArcs_inArcs (D : Digraph V E) (S : Finset V) :
    Disjoint (D.outArcs S) (D.inArcs S) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rw [mem_outArcs] at h1
  rw [mem_inArcs] at h2
  exact h2.1 h1.1

@[simp] lemma outArcs_empty (D : Digraph V E) : D.outArcs ∅ = ∅ := by ext e; simp
@[simp] lemma inArcs_empty (D : Digraph V E) : D.inArcs ∅ = ∅ := by ext e; simp
@[simp] lemma outDeg_empty (D : Digraph V E) : D.outDeg ∅ = 0 := by simp [outDeg]
@[simp] lemma inDeg_empty (D : Digraph V E) : D.inDeg ∅ = 0 := by simp [inDeg]

@[simp] lemma outArcs_reverse (D : Digraph V E) (S : Finset V) :
    D.reverse.outArcs S = D.inArcs S := by
  ext e; simp [reverse, and_comm]

@[simp] lemma inArcs_reverse (D : Digraph V E) (S : Finset V) :
    D.reverse.inArcs S = D.outArcs S := by
  ext e; simp [reverse, and_comm]

@[simp] lemma outDeg_reverse (D : Digraph V E) (S : Finset V) :
    D.reverse.outDeg S = D.inDeg S := by simp [outDeg, inDeg]

@[simp] lemma inDeg_reverse (D : Digraph V E) (S : Finset V) :
    D.reverse.inDeg S = D.outDeg S := by simp [outDeg, inDeg]

lemma inDeg_submodular (D : Digraph V E) (A B : Finset V) :
    D.inDeg (A ∩ B) + D.inDeg (A ∪ B) ≤ D.inDeg A + D.inDeg B := by
  have hsum : ∀ S : Finset V, D.inDeg S =
      ∑ e : E, if D.tail e ∉ S ∧ D.head e ∈ S then 1 else 0 := by
    intro S
    rw [inDeg, inArcs, Finset.card_filter]
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  by_cases htA : D.tail e ∈ A <;> by_cases htB : D.tail e ∈ B <;>
    by_cases hhA : D.head e ∈ A <;> by_cases hhB : D.head e ∈ B <;>
    simp [htA, htB, hhA, hhB]

lemma outDeg_submodular (D : Digraph V E) (A B : Finset V) :
    D.outDeg (A ∩ B) + D.outDeg (A ∪ B) ≤ D.outDeg A + D.outDeg B := by
  have := D.reverse.inDeg_submodular A B
  simpa using this

lemma inDeg_inter_eq_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.inDeg A = 0) (hB : D.inDeg B = 0) : D.inDeg (A ∩ B) = 0 := by
  have := D.inDeg_submodular A B
  omega

lemma inDeg_union_eq_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.inDeg A = 0) (hB : D.inDeg B = 0) : D.inDeg (A ∪ B) = 0 := by
  have := D.inDeg_submodular A B
  omega

lemma outDeg_inter_eq_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.outDeg A = 0) (hB : D.outDeg B = 0) : D.outDeg (A ∩ B) = 0 := by
  have := D.outDeg_submodular A B
  omega

lemma outDeg_union_eq_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.outDeg A = 0) (hB : D.outDeg B = 0) : D.outDeg (A ∪ B) = 0 := by
  have := D.outDeg_submodular A B
  omega

variable [DecidableEq E]

/-- Pointwise arc-indicator modularity when both `A` and `B` have `d^- = 0`. -/
lemma outArcs_indicator_modular_of_inDeg_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.inDeg A = 0) (hB : D.inDeg B = 0) (e : E) :
    (if e ∈ D.outArcs A then (1 : ℕ) else 0) + (if e ∈ D.outArcs B then 1 else 0) =
    (if e ∈ D.outArcs (A ∩ B) then 1 else 0) + (if e ∈ D.outArcs (A ∪ B) then 1 else 0) := by
  have noInA : ¬ (D.tail e ∉ A ∧ D.head e ∈ A) := by
    intro h
    have he : e ∈ D.inArcs A := mem_inArcs.mpr h
    have hpos : 0 < D.inDeg A := Finset.card_pos.mpr ⟨e, he⟩
    omega
  have noInB : ¬ (D.tail e ∉ B ∧ D.head e ∈ B) := by
    intro h
    have he : e ∈ D.inArcs B := mem_inArcs.mpr h
    have hpos : 0 < D.inDeg B := Finset.card_pos.mpr ⟨e, he⟩
    omega
  by_cases htA : D.tail e ∈ A <;> by_cases htB : D.tail e ∈ B <;>
    by_cases hhA : D.head e ∈ A <;> by_cases hhB : D.head e ∈ B <;>
    simp_all

/-- Pointwise arc-indicator modularity for filters (`d^+ = 0`). -/
lemma inArcs_indicator_modular_of_outDeg_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.outDeg A = 0) (hB : D.outDeg B = 0) (e : E) :
    (if e ∈ D.inArcs A then (1 : ℕ) else 0) + (if e ∈ D.inArcs B then 1 else 0) =
    (if e ∈ D.inArcs (A ∩ B) then 1 else 0) + (if e ∈ D.inArcs (A ∪ B) then 1 else 0) := by
  have := D.reverse.outArcs_indicator_modular_of_inDeg_zero (A := A) (B := B)
    (by simpa using hA) (by simpa using hB) e
  simpa using this

/-- Boundary modularity on ideals (`d^- = 0`). -/
lemma outDeg_modular_of_inDeg_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.inDeg A = 0) (hB : D.inDeg B = 0) :
    D.outDeg A + D.outDeg B = D.outDeg (A ∩ B) + D.outDeg (A ∪ B) := by
  have hsum : ∀ S : Finset V, D.outDeg S = ∑ e : E, if e ∈ D.outArcs S then 1 else 0 := by
    intro S
    rw [outDeg, ← Finset.card_filter]
    congr 1
    ext e
    simp
  rw [hsum, hsum, hsum, hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => D.outArcs_indicator_modular_of_inDeg_zero hA hB e

/-- Undirected boundary `C(S)` of `S`. -/
def cut (D : Digraph V E) (S : Finset V) : Finset E :=
  D.outArcs S ∪ D.inArcs S

/-- Boundary size `d(S) = |C(S)|`. -/
def cutDeg (D : Digraph V E) (S : Finset V) : ℕ :=
  (D.cut S).card

@[simp] lemma mem_cut {D : Digraph V E} {S : Finset V} {e : E} :
    e ∈ D.cut S ↔ (D.tail e ∈ S ∧ D.head e ∉ S) ∨ (D.tail e ∉ S ∧ D.head e ∈ S) := by
  simp [cut]

lemma cutDeg_eq_outDeg_add_inDeg (D : Digraph V E) (S : Finset V) :
    D.cutDeg S = D.outDeg S + D.inDeg S := by
  unfold cutDeg outDeg inDeg cut
  exact Finset.card_union_of_disjoint (D.disjoint_outArcs_inArcs S)

@[simp] lemma cut_empty (D : Digraph V E) : D.cut ∅ = ∅ := by simp [cut]
@[simp] lemma cutDeg_empty (D : Digraph V E) : D.cutDeg ∅ = 0 := by simp [cutDeg]

@[simp] lemma cut_reverse (D : Digraph V E) (S : Finset V) :
    D.reverse.cut S = D.cut S := by
  simp [cut, Finset.union_comm]

@[simp] lemma cutDeg_reverse (D : Digraph V E) (S : Finset V) :
    D.reverse.cutDeg S = D.cutDeg S := by simp [cutDeg]

lemma tail_ne_head_of_mem_cut {D : Digraph V E} {S : Finset V} {e : E}
    (he : e ∈ D.cut S) : D.tail e ≠ D.head e := by
  rw [mem_cut] at he
  intro h
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (h ▸ h1)
  · exact h1 (h.symm ▸ h2)

lemma cut_eq_outArcs_of_inDeg_zero {D : Digraph V E} {I : Finset V} (h : D.inDeg I = 0) :
    D.cut I = D.outArcs I := by
  unfold inDeg at h
  rw [Finset.card_eq_zero] at h
  simp [cut, h]

lemma cut_eq_inArcs_of_outDeg_zero {D : Digraph V E} {F : Finset V} (h : D.outDeg F = 0) :
    D.cut F = D.inArcs F := by
  unfold outDeg at h
  rw [Finset.card_eq_zero] at h
  simp [cut, h]

lemma cutDeg_eq_outDeg_of_inDeg_zero {D : Digraph V E} {I : Finset V} (h : D.inDeg I = 0) :
    D.cutDeg I = D.outDeg I := by
  rw [cutDeg_eq_outDeg_add_inDeg, h, add_zero]

lemma cutDeg_eq_inDeg_of_outDeg_zero {D : Digraph V E} {F : Finset V} (h : D.outDeg F = 0) :
    D.cutDeg F = D.inDeg F := by
  rw [cutDeg_eq_outDeg_add_inDeg, h, zero_add]

lemma cutDeg_submodular (D : Digraph V E) (A B : Finset V) :
    D.cutDeg (A ∩ B) + D.cutDeg (A ∪ B) ≤ D.cutDeg A + D.cutDeg B := by
  rw [cutDeg_eq_outDeg_add_inDeg, cutDeg_eq_outDeg_add_inDeg,
      cutDeg_eq_outDeg_add_inDeg, cutDeg_eq_outDeg_add_inDeg]
  have h1 := D.outDeg_submodular A B
  have h2 := D.inDeg_submodular A B
  omega

/-- Boundary modularity on `cutDeg` for ideals. -/
lemma cutDeg_modular_of_inDeg_zero {D : Digraph V E} {A B : Finset V}
    (hA : D.inDeg A = 0) (hB : D.inDeg B = 0) :
    D.cutDeg A + D.cutDeg B = D.cutDeg (A ∩ B) + D.cutDeg (A ∪ B) := by
  rw [cutDeg_eq_outDeg_of_inDeg_zero hA, cutDeg_eq_outDeg_of_inDeg_zero hB,
      cutDeg_eq_outDeg_of_inDeg_zero (D.inDeg_inter_eq_zero hA hB),
      cutDeg_eq_outDeg_of_inDeg_zero (D.inDeg_union_eq_zero hA hB)]
  exact D.outDeg_modular_of_inDeg_zero hA hB

/-! ### Preservation under `delLoops` -/

lemma delLoops_outArcs_card (D : Digraph V E) (S : Finset V) :
    D.delLoops.outDeg S = D.outDeg S := by
  unfold outDeg
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simpa [delLoops] using he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    have hne : D.tail e ≠ D.head e := D.tail_ne_head_of_mem_cut (Finset.mem_union_left _ he)
    exact ⟨⟨e, hne⟩, by simpa [delLoops] using he, rfl⟩

lemma delLoops_inArcs_card (D : Digraph V E) (S : Finset V) :
    D.delLoops.inDeg S = D.inDeg S := by
  unfold inDeg
  refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
  · intro e he
    simpa [delLoops] using he
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    have hne : D.tail e ≠ D.head e := D.tail_ne_head_of_mem_cut (Finset.mem_union_right _ he)
    exact ⟨⟨e, hne⟩, by simpa [delLoops] using he, rfl⟩

lemma delLoops_cutDeg (D : Digraph V E) (S : Finset V) :
    D.delLoops.cutDeg S = D.cutDeg S := by
  rw [cutDeg_eq_outDeg_add_inDeg, cutDeg_eq_outDeg_add_inDeg,
      delLoops_outArcs_card, delLoops_inArcs_card]

end BasicArcs

section Cuts

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
@[simp] lemma outArcs_compl (D : Digraph V E) (S : Finset V) :
    D.outArcs Sᶜ = D.inArcs S := by
  ext e
  simp

omit [DecidableEq E] in
@[simp] lemma inArcs_compl (D : Digraph V E) (S : Finset V) :
    D.inArcs Sᶜ = D.outArcs S := by
  ext e
  simp

@[simp] lemma cut_compl (D : Digraph V E) (S : Finset V) :
    D.cut Sᶜ = D.cut S := by
  simp [cut, Finset.union_comm]

omit [DecidableEq E] in
@[simp] lemma outDeg_compl (D : Digraph V E) (S : Finset V) :
    D.outDeg Sᶜ = D.inDeg S := by
  simp [outDeg, inDeg]

omit [DecidableEq E] in
@[simp] lemma inDeg_compl (D : Digraph V E) (S : Finset V) :
    D.inDeg Sᶜ = D.outDeg S := by
  simp [outDeg, inDeg]

@[simp] lemma cutDeg_compl (D : Digraph V E) (S : Finset V) :
    D.cutDeg Sᶜ = D.cutDeg S := by
  simp [cutDeg]

omit [DecidableEq E] in
@[simp] lemma outArcs_univ (D : Digraph V E) : D.outArcs Finset.univ = ∅ := by ext e; simp
omit [DecidableEq E] in
@[simp] lemma inArcs_univ (D : Digraph V E) : D.inArcs Finset.univ = ∅ := by ext e; simp
@[simp] lemma cut_univ (D : Digraph V E) : D.cut Finset.univ = ∅ := by simp [cut]
omit [DecidableEq E] in
@[simp] lemma outDeg_univ (D : Digraph V E) : D.outDeg Finset.univ = 0 := by simp [outDeg]
omit [DecidableEq E] in
@[simp] lemma inDeg_univ (D : Digraph V E) : D.inDeg Finset.univ = 0 := by simp [inDeg]
@[simp] lemma cutDeg_univ (D : Digraph V E) : D.cutDeg Finset.univ = 0 := by simp [cutDeg]

/-- An ideal shore is a shore `I` with `d^-(I) = 0`. -/
def IsIdealShore (D : Digraph V E) (I : Finset V) : Prop :=
  IsShore I ∧ D.inDeg I = 0

/-- A filter shore is a shore `F` with `d^+(F) = 0`. -/
def IsFilterShore (D : Digraph V E) (F : Finset V) : Prop :=
  IsShore F ∧ D.outDeg F = 0

omit [DecidableEq E] in
lemma isIdealShore_iff_isFilterShore_compl {D : Digraph V E} {I : Finset V} :
    D.IsIdealShore I ↔ D.IsFilterShore Iᶜ := by
  unfold IsIdealShore IsFilterShore
  rw [isShore_compl, outDeg_compl]

omit [DecidableEq E] in
lemma isFilterShore_iff_isIdealShore_compl {D : Digraph V E} {F : Finset V} :
    D.IsFilterShore F ↔ D.IsIdealShore Fᶜ := by
  rw [isIdealShore_iff_isFilterShore_compl, compl_compl]

omit [DecidableEq E] in
lemma isIdealShore_reverse_iff {D : Digraph V E} {S : Finset V} :
    D.reverse.IsIdealShore S ↔ D.IsFilterShore S := by
  simp [IsIdealShore, IsFilterShore]

omit [DecidableEq E] in
lemma isFilterShore_reverse_iff {D : Digraph V E} {S : Finset V} :
    D.reverse.IsFilterShore S ↔ D.IsIdealShore S := by
  simp [IsIdealShore, IsFilterShore]

/-- A dicut shore is an ideal shore with nonempty boundary `C(I)` (i.e. `d^+(I) > 0`). -/
def IsDicutShore (D : Digraph V E) (I : Finset V) : Prop :=
  D.IsIdealShore I ∧ 0 < D.outDeg I

lemma isDicutShore_iff_cut_nonempty {D : Digraph V E} {I : Finset V} :
    D.IsDicutShore I ↔ D.IsIdealShore I ∧ (D.cut I).Nonempty := by
  unfold IsDicutShore
  constructor
  · rintro ⟨hI, hpos⟩
    refine ⟨hI, ?_⟩
    rw [cut_eq_outArcs_of_inDeg_zero hI.2]
    exact Finset.card_pos.mp hpos
  · rintro ⟨hI, hne⟩
    refine ⟨hI, ?_⟩
    rw [cut_eq_outArcs_of_inDeg_zero hI.2] at hne
    exact Finset.card_pos.mpr hne

omit [DecidableEq E] in
lemma isDicutShore_reverse_iff {D : Digraph V E} {I : Finset V} :
    D.reverse.IsDicutShore I ↔ D.IsDicutShore Iᶜ := by
  unfold IsDicutShore IsIdealShore
  rw [isShore_compl, inDeg_reverse, outDeg_reverse, inDeg_compl, outDeg_compl]

/-- `D` has a dicut. -/
def HasDicut (D : Digraph V E) : Prop :=
  ∃ I : Finset V, D.IsDicutShore I

omit [DecidableEq E] in
lemma hasDicut_reverse_iff (D : Digraph V E) :
    D.reverse.HasDicut ↔ D.HasDicut := by
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨Iᶜ, isDicutShore_reverse_iff.mp hI⟩
  · rintro ⟨I, hI⟩
    refine ⟨Iᶜ, ?_⟩
    rw [isDicutShore_reverse_iff, compl_compl]
    exact hI

/-- A dijoin meets every dicut of `D`. -/
def IsDijoin (D : Digraph V E) (J : Finset E) : Prop :=
  ∀ I : Finset V, D.IsDicutShore I → (D.cut I ∩ J).Nonempty

lemma isDijoin_reverse_iff {D : Digraph V E} {J : Finset E} :
    D.reverse.IsDijoin J ↔ D.IsDijoin J := by
  constructor
  · intro h I hI
    have hI' : D.reverse.IsDicutShore Iᶜ := by
      rwa [isDicutShore_reverse_iff, compl_compl]
    simpa using h Iᶜ hI'
  · intro h I hI
    have hI' : D.IsDicutShore Iᶜ := isDicutShore_reverse_iff.mp hI
    simpa using h Iᶜ hI'

/-- `D` packs `k` pairwise arc-disjoint dijoins. -/
def PacksDijoins (D : Digraph V E) (k : ℕ) : Prop :=
  ∃ f : Fin k → Finset E,
    (∀ i : Fin k, D.IsDijoin (f i)) ∧ Pairwise (fun i j => Disjoint (f i) (f j))

lemma packsDijoins_zero (D : Digraph V E) : D.PacksDijoins 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma packsDijoins_one (D : Digraph V E) : D.PacksDijoins 1 := by
  refine ⟨fun _ => Finset.univ, ?_, ?_⟩
  · intro _ I hI
    rw [Finset.inter_univ]
    exact (isDicutShore_iff_cut_nonempty.mp hI).2
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

lemma packsDijoins_mono {D : Digraph V E} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : D.PacksDijoins k₂) : D.PacksDijoins k₁ := by
  rcases h with ⟨f, hf, hdisj⟩
  refine ⟨fun i => f (Fin.castLE hle i), fun i => hf _, ?_⟩
  intro i j hij
  exact hdisj (fun h' => hij (Fin.castLE_injective hle h'))

lemma packsDijoins_reverse_iff {D : Digraph V E} {k : ℕ} :
    D.reverse.PacksDijoins k ↔ D.PacksDijoins k := by
  unfold PacksDijoins
  simp only [isDijoin_reverse_iff]

/-- A `k`-coloring of arcs hitting every dicut in all `k` colors. -/
def IsDijoinColoring (D : Digraph V E) (k : ℕ) (c : E → Fin k) : Prop :=
  ∀ I : Finset V, D.IsDicutShore I → ∀ i : Fin k, ∃ e ∈ D.cut I, c e = i

lemma isDijoinColoring_reverse_iff {D : Digraph V E} {k : ℕ} {c : E → Fin k} :
    D.reverse.IsDijoinColoring k c ↔ D.IsDijoinColoring k c := by
  constructor
  · intro h I hI i
    have hI' : D.reverse.IsDicutShore Iᶜ := by
      rwa [isDicutShore_reverse_iff, compl_compl]
    simpa using h Iᶜ hI' i
  · intro h I hI i
    have hI' : D.IsDicutShore Iᶜ := isDicutShore_reverse_iff.mp hI
    simpa using h Iᶜ hI' i

lemma packsDijoins_iff_exists_coloring {D : Digraph V E} {k : ℕ} (hk : 1 ≤ k) :
    D.PacksDijoins k ↔ ∃ c : E → Fin k, D.IsDijoinColoring k c := by
  constructor
  · rintro ⟨f, hf, hdisj⟩
    classical
    let c : E → Fin k := fun e =>
      if h : ∃ i : Fin k, e ∈ f i then Classical.choose h else ⟨0, hk⟩
    refine ⟨c, ?_⟩
    intro I hI i
    rcases hf i I hI with ⟨e, he⟩
    rw [Finset.mem_inter] at he
    refine ⟨e, he.1, ?_⟩
    have hex : ∃ j : Fin k, e ∈ f j := ⟨i, he.2⟩
    have hchoose : e ∈ f (Classical.choose hex) := Classical.choose_spec hex
    have heq : Classical.choose hex = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) hchoose he.2
    simp [c, hex, heq]
  · rintro ⟨c, hc⟩
    refine ⟨fun i => Finset.univ.filter (fun e => c e = i), ?_, ?_⟩
    · intro i I hI
      rcases hc I hI i with ⟨e, heC, hec⟩
      exact ⟨e, Finset.mem_inter.mpr ⟨heC, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hec⟩⟩⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro e hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hij (hi.symm.trans hj)

/-- Minimum size `τ(D)` of a dicut of `D` (0 when `D` has no dicut). -/
noncomputable def tau (D : Digraph V E) : ℕ :=
  sInf {n : ℕ | ∃ I : Finset V, D.IsDicutShore I ∧ D.cutDeg I = n}

/-- Maximum number `ν(D)` of pairwise arc-disjoint dijoins of `D`. -/
noncomputable def nu (D : Digraph V E) : ℕ :=
  sSup {k : ℕ | D.PacksDijoins k}

lemma tau_le_cutDeg {D : Digraph V E} {I : Finset V} (hI : D.IsDicutShore I) :
    D.tau ≤ D.cutDeg I :=
  Nat.sInf_le ⟨I, hI, rfl⟩

lemma exists_dicut_eq_tau {D : Digraph V E} (hD : D.HasDicut) :
    ∃ I : Finset V, D.IsDicutShore I ∧ D.cutDeg I = D.tau := by
  rcases hD with ⟨I₀, hI₀⟩
  exact Nat.sInf_mem (s := {n : ℕ | ∃ I : Finset V, D.IsDicutShore I ∧ D.cutDeg I = n})
    ⟨D.cutDeg I₀, I₀, hI₀, rfl⟩

lemma le_tau_iff {D : Digraph V E} (hD : D.HasDicut) {m : ℕ} :
    m ≤ D.tau ↔ ∀ I : Finset V, D.IsDicutShore I → m ≤ D.cutDeg I := by
  constructor
  · intro hm I hI
    exact le_trans hm (D.tau_le_cutDeg hI)
  · intro h
    rcases D.exists_dicut_eq_tau hD with ⟨I, hI, hEq⟩
    rw [← hEq]
    exact h I hI

lemma tau_pos {D : Digraph V E} (hD : D.HasDicut) : 0 < D.tau := by
  rcases D.exists_dicut_eq_tau hD with ⟨I, hI, hEq⟩
  rw [← hEq, cutDeg_eq_outDeg_of_inDeg_zero hI.1.2]
  exact hI.2

lemma packsDijoins_le_cutDeg {D : Digraph V E} {k : ℕ} {I : Finset V}
    (hI : D.IsDicutShore I) (hk : D.PacksDijoins k) : k ≤ D.cutDeg I := by
  rcases hk with ⟨f, hf, hdisj⟩
  classical
  let pick : Fin k → E := fun i => (hf i I hI).choose
  have hpick_mem : ∀ i, pick i ∈ D.cut I := fun i =>
    (Finset.mem_inter.mp (hf i I hI).choose_spec).1
  have hpick_f : ∀ i, pick i ∈ f i := fun i =>
    (Finset.mem_inter.mp (hf i I hI).choose_spec).2
  have hinj : Function.Injective pick := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hpick_f i) (hij ▸ hpick_f j)
  have hsub : Finset.univ.image pick ⊆ D.cut I :=
    Finset.image_subset_iff.mpr (fun i _ => hpick_mem i)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

lemma bddAbove_packsDijoins {D : Digraph V E} (hD : D.HasDicut) :
    BddAbove {k : ℕ | D.PacksDijoins k} := by
  rcases hD with ⟨I, hI⟩
  exact ⟨D.cutDeg I, fun _ hk => D.packsDijoins_le_cutDeg hI hk⟩

lemma le_nu_iff {D : Digraph V E} (hD : D.HasDicut) {k : ℕ} :
    k ≤ D.nu ↔ D.PacksDijoins k := by
  constructor
  · intro hk
    have hmem : D.nu ∈ {m : ℕ | D.PacksDijoins m} :=
      Nat.sSup_mem ⟨0, D.packsDijoins_zero⟩ (D.bddAbove_packsDijoins hD)
    exact D.packsDijoins_mono hk hmem
  · intro hk
    exact le_csSup (D.bddAbove_packsDijoins hD) hk

lemma nu_le_tau {D : Digraph V E} (hD : D.HasDicut) : D.nu ≤ D.tau := by
  rcases D.exists_dicut_eq_tau hD with ⟨I, hI, hEq⟩
  rw [← hEq]
  exact D.packsDijoins_le_cutDeg hI ((D.le_nu_iff hD).mp le_rfl)

@[simp] lemma tau_reverse (D : Digraph V E) : D.reverse.tau = D.tau := by
  unfold tau
  congr 1
  ext n
  constructor
  · rintro ⟨I, hI, hEq⟩
    exact ⟨Iᶜ, isDicutShore_reverse_iff.mp hI, by simpa using hEq⟩
  · rintro ⟨I, hI, hEq⟩
    refine ⟨Iᶜ, ?_, by simpa using hEq⟩
    rwa [isDicutShore_reverse_iff, compl_compl]

@[simp] lemma nu_reverse (D : Digraph V E) : D.reverse.nu = D.nu := by
  unfold nu
  congr 1
  ext k
  exact packsDijoins_reverse_iff

/-- `D` is `d`-edge-connected (underlying multigraph has every shore cut of size at least `d`). -/
def IsEdgeConnected (D : Digraph V E) (d : ℕ) : Prop :=
  ∀ S : Finset V, IsShore S → d ≤ D.cutDeg S

lemma isEdgeConnected_reverse_iff {D : Digraph V E} {d : ℕ} :
    D.reverse.IsEdgeConnected d ↔ D.IsEdgeConnected d := by
  unfold IsEdgeConnected
  simp only [cutDeg_reverse]

lemma isEdgeConnected_mono {D : Digraph V E} {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
    (h : D.IsEdgeConnected d₂) : D.IsEdgeConnected d₁ :=
  fun S hS => le_trans hle (h S hS)

lemma edgeConnected_le_tau {D : Digraph V E} {d : ℕ} (hD : D.HasDicut)
    (hec : D.IsEdgeConnected d) : d ≤ D.tau := by
  rw [D.le_tau_iff hD]
  intro I hI
  exact hec I hI.1.1

lemma delLoops_isIdealShore_iff (D : Digraph V E) (I : Finset V) :
    D.delLoops.IsIdealShore I ↔ D.IsIdealShore I := by
  simp [IsIdealShore, delLoops_inArcs_card]

lemma delLoops_isDicutShore_iff (D : Digraph V E) (I : Finset V) :
    D.delLoops.IsDicutShore I ↔ D.IsDicutShore I := by
  simp [IsDicutShore, delLoops_isIdealShore_iff, delLoops_outArcs_card]

lemma delLoops_hasDicut_iff (D : Digraph V E) :
    D.delLoops.HasDicut ↔ D.HasDicut := by
  simp [HasDicut, delLoops_isDicutShore_iff]

lemma delLoops_tau (D : Digraph V E) : D.delLoops.tau = D.tau := by
  unfold tau
  simp only [delLoops_isDicutShore_iff, delLoops_cutDeg]

lemma delLoops_packsDijoins_iff (D : Digraph V E) (k : ℕ) :
    D.delLoops.PacksDijoins k ↔ D.PacksDijoins k := by
  constructor
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i => (f i).image Subtype.val, ?_, ?_⟩
    · intro i I hI
      rcases hf i I ((D.delLoops_isDicutShore_iff I).mpr hI) with ⟨e, he⟩
      rw [Finset.mem_inter] at he
      refine ⟨e.1, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem _ he.2⟩⟩
      simpa [delLoops] using he.1
    · intro i j hij
      rw [Finset.disjoint_left]
      intro e hi hj
      rcases Finset.mem_image.mp hi with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hj with ⟨e₂, he₂, heq⟩
      have : e₁ = e₂ := Subtype.ext heq.symm
      exact Finset.disjoint_left.mp (hdisj hij) he₁ (this ▸ he₂)
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i => Finset.univ.filter (fun e => e.1 ∈ f i), ?_, ?_⟩
    · intro i I hI
      rcases hf i I ((D.delLoops_isDicutShore_iff I).mp hI) with ⟨e, he⟩
      rw [Finset.mem_inter] at he
      have hne : D.tail e ≠ D.head e := D.tail_ne_head_of_mem_cut he.1
      refine ⟨⟨e, hne⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · simpa [delLoops] using he.1
      · simp [he.2]
    · intro i j hij
      rw [Finset.disjoint_left]
      intro e hi hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact Finset.disjoint_left.mp (hdisj hij) hi hj

lemma delLoops_nu (D : Digraph V E) : D.delLoops.nu = D.nu := by
  unfold nu
  simp only [delLoops_packsDijoins_iff]

/-! ### Vertex degrees and handshaking -/

lemma sum_cutDeg_singletons (D : Digraph V E) (hL : D.IsLoopless) :
    ∑ v : V, D.cutDeg {v} = 2 * Fintype.card E := by
  have h1 : ∀ v : V, D.cutDeg {v} =
      (Finset.univ.filter (fun e : E => D.tail e = v)).card +
      (Finset.univ.filter (fun e : E => D.head e = v)).card := by
    intro v
    rw [cutDeg_eq_outDeg_add_inDeg]
    congr 1
    · unfold outDeg outArcs
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hh => hL e (h.trans hh.symm)⟩⟩
    · unfold inDeg inArcs
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨fun ht => hL e (ht.trans h.symm), h⟩⟩
  simp_rw [h1, Finset.sum_add_distrib]
  have htail : ∑ v : V, (Finset.univ.filter (fun e : E => D.tail e = v)).card = Fintype.card E := by
    rw [← Finset.card_univ (α := E)]
    exact Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
      (g := D.tail) |>.trans (by simp)
  have hhead : ∑ v : V, (Finset.univ.filter (fun e : E => D.head e = v)).card = Fintype.card E := by
    rw [← Finset.card_univ (α := E)]
    exact Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := Finset.univ)
      (g := D.head) |>.trans (by simp)
  omega

end Cuts

/-! ### Contraction pullback identities -/

section Preimage

/-- Preimage of a vertex subset under `f : V → W`. -/
def preimageFinset [Fintype V] [DecidableEq W] (f : V → W) (S : Finset W) : Finset V :=
  Finset.univ.filter (fun v => f v ∈ S)

@[simp] lemma mem_preimageFinset [Fintype V] [DecidableEq W]
    {f : V → W} {S : Finset W} {v : V} :
    v ∈ preimageFinset f S ↔ f v ∈ S := by
  simp [preimageFinset]

end Preimage

section Contract

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype W] [DecidableEq W]

omit [DecidableEq E] [Fintype W] in
lemma outArcs_contractMap (D : Digraph V E) (f : V → W) (S : Finset W) :
    (D.contractMap f).outArcs S = D.outArcs (preimageFinset f S) := by
  ext e
  simp [contractMap]

omit [DecidableEq E] [Fintype W] in
lemma inArcs_contractMap (D : Digraph V E) (f : V → W) (S : Finset W) :
    (D.contractMap f).inArcs S = D.inArcs (preimageFinset f S) := by
  ext e
  simp [contractMap]

omit [Fintype W] in
lemma cut_contractMap (D : Digraph V E) (f : V → W) (S : Finset W) :
    (D.contractMap f).cut S = D.cut (preimageFinset f S) := by
  simp [cut, outArcs_contractMap, inArcs_contractMap]

omit [DecidableEq E] [Fintype W] in
lemma outDeg_contractMap (D : Digraph V E) (f : V → W) (S : Finset W) :
    (D.contractMap f).outDeg S = D.outDeg (preimageFinset f S) := by
  simp [outDeg, outArcs_contractMap]

omit [DecidableEq E] [Fintype W] in
lemma inDeg_contractMap (D : Digraph V E) (f : V → W) (S : Finset W) :
    (D.contractMap f).inDeg S = D.inDeg (preimageFinset f S) := by
  simp [inDeg, inArcs_contractMap]

omit [Fintype W] in
lemma cutDeg_contractMap (D : Digraph V E) (f : V → W) (S : Finset W) :
    (D.contractMap f).cutDeg S = D.cutDeg (preimageFinset f S) := by
  simp [cutDeg, cut_contractMap]

lemma isShore_preimageFinset_of_surjective {f : V → W} (hf : Function.Surjective f)
    {S : Finset W} (hS : IsShore S) : IsShore (preimageFinset f S) := by
  rw [isShore_iff] at hS ⊢
  rcases hS with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
  rcases hf w₁ with ⟨v₁, rfl⟩
  rcases hf w₂ with ⟨v₂, rfl⟩
  refine ⟨⟨v₁, by simpa using hw₁⟩, ⟨v₂, ?_⟩⟩
  simp only [Finset.mem_compl, mem_preimageFinset]
  exact Finset.mem_compl.mp hw₂

omit [DecidableEq E] in
lemma isIdealShore_preimageFinset_of_surjective {D : Digraph V E} {f : V → W}
    (hf : Function.Surjective f) {S : Finset W} (hS : (D.contractMap f).IsIdealShore S) :
    D.IsIdealShore (preimageFinset f S) :=
  ⟨isShore_preimageFinset_of_surjective hf hS.1, by rw [← inDeg_contractMap]; exact hS.2⟩

omit [DecidableEq E] in
lemma isDicutShore_preimageFinset_of_surjective {D : Digraph V E} {f : V → W}
    (hf : Function.Surjective f) {S : Finset W} (hS : (D.contractMap f).IsDicutShore S) :
    D.IsDicutShore (preimageFinset f S) :=
  ⟨isIdealShore_preimageFinset_of_surjective hf hS.1, by rw [← outDeg_contractMap]; exact hS.2⟩

lemma contractMap_dicut_ge {D : Digraph V E} {f : V → W} (hf : Function.Surjective f)
    {t : ℕ} (ht : ∀ I : Finset V, D.IsDicutShore I → t ≤ D.cutDeg I) :
    ∀ S : Finset W, (D.contractMap f).IsDicutShore S → t ≤ (D.contractMap f).cutDeg S := by
  intro S hS
  rw [cutDeg_contractMap]
  exact ht _ (isDicutShore_preimageFinset_of_surjective hf hS)

lemma contractMap_edgeConnected {D : Digraph V E} {f : V → W} (hf : Function.Surjective f)
    {d : ℕ} (hd : D.IsEdgeConnected d) : (D.contractMap f).IsEdgeConnected d := by
  intro S hS
  rw [cutDeg_contractMap]
  exact hd _ (isShore_preimageFinset_of_surjective hf hS)

end Contract

end Digraph

end WoodallStrictQuarter
