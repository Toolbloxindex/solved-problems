module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Basic Definitions for Crawford-Kahrl-Nerem-Cummins-Gedeon Conjecture 4.15

Primary source:
Peter Crawford-Kahrl, Robert R. Nerem, Bree Cummins, and Tomas Gedeon,
"Genetic networks encode secrets of their past",
*Journal of Theoretical Biology* **541** (2022), 111092 (`arXiv:2107.12352v1`),
Definitions 4.6-4.14, Corollary 4.12, and Conjecture 4.15.

This module defines all four labeled graph models (undirected/directed x loopless/looped)
and their four `S_n`-quotient unlabeled models via the unified edge-slot type `Slot m n`,
together with vertex duplication `dupVertex`, pairwise distinguishability `Distinguishable`,
distinguishability number `Dnum`, empirical label distribution `empDist`, expected
distinguishability `expectedD`, distinguishability deviation `distDev`, the Conjecture 4.15
sets `inUn` and `inUnPt`, `S_n`-invariance, and Corollary 4.12 (`Dnum (dupVertex G d) ≤ Dnum G`).
-/

namespace CrawfordKahrlGedeon

open Finset

/-- Helper: mapping an unordered pair by an injective function preserves diagonality. -/
theorem sym2_map_isDiag_iff {α β : Type*} {f : α → β} (hf : Function.Injective f) (e : Sym2 α) :
    (e.map f).IsDiag ↔ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b => simp [Sym2.map_mk, hf.eq_iff]

/-- The four labeled graph models: undirected/directed x loopless/looped. -/
inductive GraphModel : Type
  | undirLoopless
  | undirLooped
  | dirLoopless
  | dirLooped
  deriving DecidableEq, Repr

/-- Exact admissible edge-slot type `S` of cardinality `M(m, n)` on vertex set `Fin n`. -/
abbrev Slot (m : GraphModel) (n : ℕ) : Type :=
  match m with
  | .undirLoopless => {e : Sym2 (Fin n) // ¬ e.IsDiag}
  | .undirLooped   => Sym2 (Fin n)
  | .dirLoopless   => {e : Fin n × Fin n // e.1 ≠ e.2}
  | .dirLooped     => Fin n × Fin n

instance instDecidableEqSlot (m : GraphModel) (n : ℕ) : DecidableEq (Slot m n) :=
  match m with
  | .undirLoopless => inferInstance
  | .undirLooped   => inferInstance
  | .dirLoopless   => inferInstance
  | .dirLooped     => inferInstance

instance instFintypeSlot (m : GraphModel) (n : ℕ) : Fintype (Slot m n) :=
  match m with
  | .undirLoopless => inferInstance
  | .undirLooped   => inferInstance
  | .dirLoopless   => inferInstance
  | .dirLooped     => inferInstance

/-- Exact cardinality `M(m, n) = |Slot m n|` in each of the four graph models. -/
theorem card_slot_undirLoopless (n : ℕ) :
    Fintype.card (Slot .undirLoopless n) = n.choose 2 := by
  change Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} = n.choose 2
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin]

theorem card_slot_undirLooped (n : ℕ) :
    Fintype.card (Slot .undirLooped n) = (n + 1).choose 2 := by
  change Fintype.card (Sym2 (Fin n)) = (n + 1).choose 2
  rw [Sym2.card, Fintype.card_fin]

theorem card_slot_dirLoopless (n : ℕ) :
    Fintype.card (Slot .dirLoopless n) = n * (n - 1) := by
  change Fintype.card {e : Fin n × Fin n // e.1 ≠ e.2} = n * (n - 1)
  have h1 : Fintype.card {e : Fin n × Fin n // e.1 ≠ e.2} +
      Fintype.card {e : Fin n × Fin n // e.1 = e.2} = Fintype.card (Fin n × Fin n) := by
    rw [Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
  have hdiag : Fintype.card {e : Fin n × Fin n // e.1 = e.2} = n := by
    let e : Fin n ≃ {p : Fin n × Fin n // p.1 = p.2} :=
      { toFun := fun i => ⟨(i, i), rfl⟩
        invFun := fun p => p.1.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨a, b⟩, h⟩ => by cases h; rfl }
    rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [hdiag, Fintype.card_prod, Fintype.card_fin] at h1
  cases n with
  | zero => simp at h1 ⊢
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    omega

theorem card_slot_dirLooped (n : ℕ) :
    Fintype.card (Slot .dirLooped n) = n * n := by
  change Fintype.card (Fin n × Fin n) = n * n
  rw [Fintype.card_prod, Fintype.card_fin]

theorem card_slot_ge_choose_two (m : GraphModel) (n : ℕ) :
    n.choose 2 ≤ Fintype.card (Slot m n) := by
  cases m with
  | undirLoopless => rw [card_slot_undirLoopless]
  | undirLooped =>
    rw [card_slot_undirLooped]
    exact Nat.choose_le_choose 2 (Nat.le_succ n)
  | dirLoopless =>
    rw [card_slot_dirLoopless, Nat.choose_two_right]
    exact Nat.div_le_self _ 2
  | dirLooped =>
    rw [card_slot_dirLooped, Nat.choose_two_right]
    exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1))

theorem card_slot_pos (m : GraphModel) {n : ℕ} (hn : 2 ≤ n) :
    0 < Fintype.card (Slot m n) := by
  have h : 0 < n.choose 2 := Nat.choose_pos hn
  exact lt_of_lt_of_le h (card_slot_ge_choose_two m n)

/-- An edge-labeled graph in model `m` on `Fin n` with alphabet `Fin q`:
`none` = absent edge, `some a` = present edge carrying label `a : Fin q`. -/
abbrev LGraph (m : GraphModel) (n q : ℕ) : Type :=
  Slot m n → Option (Fin q)

theorem card_LGraph (m : GraphModel) (n q : ℕ) :
    Fintype.card (LGraph m n q) = (q + 1) ^ Fintype.card (Slot m n) := by
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- Present edge set `E(G) ⊆ Slot m n`. -/
def edgeSet {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Finset (Slot m n) :=
  Finset.univ.filter fun e => (G e).isSome

theorem mem_edgeSet {m : GraphModel} {n q : ℕ} {G : LGraph m n q} {e : Slot m n} :
    e ∈ edgeSet G ↔ (G e).isSome := by
  simp [edgeSet]

/-- Vertex projection collapsing the fresh duplicate `Fin.last n` onto `d : Fin n`. -/
def collapseVert {n : ℕ} (d : Fin n) (i : Fin (n + 1)) : Fin n :=
  if h : i.val < n then ⟨i.val, h⟩ else d

@[simp]
theorem collapseVert_castSucc {n : ℕ} (d u : Fin n) :
    collapseVert d u.castSucc = u := by
  simp [collapseVert, u.isLt]

@[simp]
theorem collapseVert_last {n : ℕ} (d : Fin n) :
    collapseVert d (Fin.last n) = d := by
  simp [collapseVert]

theorem collapseVert_eq_iff {n : ℕ} (d : Fin n) (u v : Fin (n + 1)) (huv : u ≠ v) :
    collapseVert d u = collapseVert d v ↔
      (u = d.castSucc ∧ v = Fin.last n) ∨ (u = Fin.last n ∧ v = d.castSucc) := by
  revert huv
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · refine Fin.lastCases ?_ (fun v' => ?_) v
    · intro huv; exact (huv rfl).elim
    · intro _
      have hne : Fin.last n ≠ d.castSucc := (Fin.castSucc_ne_last d).symm
      simp only [collapseVert_last, collapseVert_castSucc, hne, false_and, false_or, true_and]
      constructor
      · intro h; exact congrArg Fin.castSucc h.symm
      · intro h; exact (Fin.castSucc_inj.mp h).symm
  · refine Fin.lastCases ?_ (fun v' => ?_) v
    · intro _
      simp only [collapseVert_castSucc, collapseVert_last, Fin.castSucc_ne_last, false_and,
        or_false, and_true]
      constructor
      · intro h; exact congrArg Fin.castSucc h
      · intro h; exact Fin.castSucc_inj.mp h
    · intro huv
      simp only [collapseVert_castSucc, Fin.castSucc_ne_last, and_false, false_and, or_self,
        iff_false]
      intro h
      exact huv (congrArg Fin.castSucc h)

/-- Exact vertex duplication `D_d(G)` (CKNCG Def. 4.6) across all 4 graph models:
fresh vertex `d' = Fin.last n` inherits all incident edges/labels of `d`, and in looped
models a self-loop at `d` creates `(d, d'), (d', d), (d', d')` (or `{d, d'}, {d'}`). -/
def dupVertex {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    LGraph m (n + 1) q :=
  match m with
  | .undirLoopless => fun e =>
      let e' := e.1.map (collapseVert d)
      if h : e'.IsDiag then none else G ⟨e', h⟩
  | .undirLooped => fun e => G (e.map (collapseVert d))
  | .dirLoopless => fun e =>
      let u' := collapseVert d e.1.1
      let v' := collapseVert d e.1.2
      if h : u' = v' then none else G ⟨(u', v'), h⟩
  | .dirLooped => fun e => G (collapseVert d e.1, collapseVert d e.2)

/-- Pairwise distinguishability relation on `Fin n` (CKNCG Def. 4.7): distinct `u, v` share
a common neighbor (directed: common out-neighbor OR common in-neighbor) with differing labels. -/
def Distinguishable {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (u v : Fin n) : Prop :=
  u ≠ v ∧
  match m with
  | .undirLoopless => ∃ (k : Fin n) (huk : ¬ (s(u, k)).IsDiag) (hvk : ¬ (s(v, k)).IsDiag)
      (a b : Fin q), G ⟨s(u, k), huk⟩ = some a ∧ G ⟨s(v, k), hvk⟩ = some b ∧ a ≠ b
  | .undirLooped => ∃ (k : Fin n) (a b : Fin q),
      G s(u, k) = some a ∧ G s(v, k) = some b ∧ a ≠ b
  | .dirLoopless =>
      (∃ (k : Fin n) (huk : u ≠ k) (hvk : v ≠ k) (a b : Fin q),
        G ⟨(u, k), huk⟩ = some a ∧ G ⟨(v, k), hvk⟩ = some b ∧ a ≠ b) ∨
      (∃ (k : Fin n) (hku : k ≠ u) (hkv : k ≠ v) (a b : Fin q),
        G ⟨(k, u), hku⟩ = some a ∧ G ⟨(k, v), hkv⟩ = some b ∧ a ≠ b)
  | .dirLooped =>
      (∃ (k : Fin n) (a b : Fin q), G (u, k) = some a ∧ G (v, k) = some b ∧ a ≠ b) ∨
      (∃ (k : Fin n) (a b : Fin q), G (k, u) = some a ∧ G (k, v) = some b ∧ a ≠ b)

theorem distinguishable_symm {m : GraphModel} {n q : ℕ} (G : LGraph m n q) {u v : Fin n}
    (h : Distinguishable G u v) : Distinguishable G v u := by
  refine ⟨h.1.symm, ?_⟩
  cases m with
  | undirLoopless =>
    rcases h.2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩
    exact ⟨k, hvk, huk, b, a, hb, ha, hab.symm⟩
  | undirLooped =>
    rcases h.2 with ⟨k, a, b, ha, hb, hab⟩
    exact ⟨k, b, a, hb, ha, hab.symm⟩
  | dirLoopless =>
    rcases h.2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩
    · exact Or.inl ⟨k, hvk, huk, b, a, hb, ha, hab.symm⟩
    · exact Or.inr ⟨k, hkv, hku, b, a, hb, ha, hab.symm⟩
  | dirLooped =>
    rcases h.2 with ⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩
    · exact Or.inl ⟨k, b, a, hb, ha, hab.symm⟩
    · exact Or.inr ⟨k, b, a, hb, ha, hab.symm⟩

/-- Auxiliary undirected distinguishability graph `D(G)` (CKNCG Def. 4.11). -/
def distGraph {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : SimpleGraph (Fin n) where
  Adj := Distinguishable G
  symm := ⟨fun _ _ h => ⟨h.1.symm, match m, G, h.2 with
    | .undirLoopless, _, ⟨k, huk, hvk, a, b, ha, hb, hab⟩ => ⟨k, hvk, huk, b, a, hb, ha, hab.symm⟩
    | .undirLooped, _, ⟨k, a, b, ha, hb, hab⟩ => ⟨k, b, a, hb, ha, hab.symm⟩
    | .dirLoopless, _, Or.inl ⟨k, huk, hvk, a, b, ha, hb, hab⟩ =>
        Or.inl ⟨k, hvk, huk, b, a, hb, ha, hab.symm⟩
    | .dirLoopless, _, Or.inr ⟨k, hku, hkv, a, b, ha, hb, hab⟩ =>
        Or.inr ⟨k, hkv, hku, b, a, hb, ha, hab.symm⟩
    | .dirLooped, _, Or.inl ⟨k, a, b, ha, hb, hab⟩ => Or.inl ⟨k, b, a, hb, ha, hab.symm⟩
    | .dirLooped, _, Or.inr ⟨k, a, b, ha, hb, hab⟩ => Or.inr ⟨k, b, a, hb, ha, hab.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Distinguishability number `D(G) := ω(D(G))` (CKNCG Def. 4.13). -/
noncomputable def Dnum {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℕ :=
  (distGraph G).cliqueNum

theorem one_le_Dnum {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n) (G : LGraph m n q) :
    1 ≤ Dnum G := by
  unfold Dnum
  have hcl : (distGraph G).IsClique ({⟨0, hn⟩} : Finset (Fin n)) := by
    simp [SimpleGraph.IsClique]
  simpa using hcl.card_le_cliqueNum

theorem Dnum_le_card {m : GraphModel} {n q : ℕ} (G : LGraph m n q) :
    Dnum G ≤ n := by
  unfold Dnum
  obtain ⟨S, hS⟩ := (distGraph G).exists_isNClique_cliqueNum
  rw [← hS.card_eq]
  exact le_trans (Finset.card_le_univ S) (by simp)

/-- CKNCG Corollary 4.12 (step 1): `d` and its duplicate `d' = Fin.last n` are never
distinguishable in `D_d(G)`. -/
theorem not_distinguishable_dup_pair {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    ¬ Distinguishable (dupVertex G d) d.castSucc (Fin.last n) := by
  rintro ⟨_, h⟩
  cases m with
  | undirLoopless =>
    rcases h with ⟨k, huk, hvk, a, b, ha, hb, hab⟩
    simp only [dupVertex, Sym2.map_mk, collapseVert_castSucc, collapseVert_last] at ha hb
    rw [ha] at hb
    exact hab (Option.some.inj hb)
  | undirLooped =>
    rcases h with ⟨k, a, b, ha, hb, hab⟩
    simp only [dupVertex, Sym2.map_mk, collapseVert_castSucc, collapseVert_last] at ha hb
    rw [ha] at hb
    exact hab (Option.some.inj hb)
  | dirLoopless =>
    rcases h with ⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩
    · simp only [dupVertex, collapseVert_castSucc, collapseVert_last] at ha hb
      rw [ha] at hb
      exact hab (Option.some.inj hb)
    · simp only [dupVertex, collapseVert_castSucc, collapseVert_last] at ha hb
      rw [ha] at hb
      exact hab (Option.some.inj hb)
  | dirLooped =>
    rcases h with ⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩
    · simp only [dupVertex, collapseVert_castSucc, collapseVert_last] at ha hb
      rw [ha] at hb
      exact hab (Option.some.inj hb)
    · simp only [dupVertex, collapseVert_castSucc, collapseVert_last] at ha hb
      rw [ha] at hb
      exact hab (Option.some.inj hb)

/-- CKNCG Corollary 4.12 (step 2): distinguishability in `D_d(G)` projects under
`collapseVert d` onto distinguishability in `G`. -/
theorem distinguishable_collapse_of_dupVertex {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (d : Fin n) {u v : Fin (n + 1)}
    (hne : collapseVert d u ≠ collapseVert d v)
    (hdist : Distinguishable (dupVertex G d) u v) :
    Distinguishable G (collapseVert d u) (collapseVert d v) := by
  refine ⟨hne, ?_⟩
  cases m with
  | undirLoopless =>
    rcases hdist.2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩
    change (if h : (s(u, k).map (collapseVert d)).IsDiag then none
      else G ⟨s(u, k).map (collapseVert d), h⟩) = some a at ha
    change (if h : (s(v, k).map (collapseVert d)).IsDiag then none
      else G ⟨s(v, k).map (collapseVert d), h⟩) = some b at hb
    by_cases h1 : (s(u, k).map (collapseVert d)).IsDiag
    · rw [dite_eq_left h1] at ha; cases ha
    · rw [dite_eq_right h1] at ha
      by_cases h2 : (s(v, k).map (collapseVert d)).IsDiag
      · rw [dite_eq_left h2] at hb; cases hb
      · rw [dite_eq_right h2] at hb
        have h1' : ¬ (s(collapseVert d u, collapseVert d k)).IsDiag := by
          simpa [Sym2.map_mk] using h1
        have h2' : ¬ (s(collapseVert d v, collapseVert d k)).IsDiag := by
          simpa [Sym2.map_mk] using h2
        refine ⟨collapseVert d k, h1', h2', a, b, ?_, ?_, hab⟩
        · convert ha using 2; exact Subtype.ext (Sym2.map_mk (collapseVert d) u k).symm
        · convert hb using 2; exact Subtype.ext (Sym2.map_mk (collapseVert d) v k).symm
  | undirLooped =>
    rcases hdist.2 with ⟨k, a, b, ha, hb, hab⟩
    simp only [dupVertex, Sym2.map_mk] at ha hb
    exact ⟨collapseVert d k, a, b, ha, hb, hab⟩
  | dirLoopless =>
    rcases hdist.2 with ⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩
    · change (if h : collapseVert d u = collapseVert d k then none
        else G ⟨(collapseVert d u, collapseVert d k), h⟩) = some a at ha
      change (if h : collapseVert d v = collapseVert d k then none
        else G ⟨(collapseVert d v, collapseVert d k), h⟩) = some b at hb
      by_cases h1 : collapseVert d u = collapseVert d k
      · rw [dite_eq_left h1] at ha; cases ha
      · rw [dite_eq_right h1] at ha
        by_cases h2 : collapseVert d v = collapseVert d k
        · rw [dite_eq_left h2] at hb; cases hb
        · rw [dite_eq_right h2] at hb
          exact Or.inl ⟨collapseVert d k, h1, h2, a, b, ha, hb, hab⟩
    · change (if h : collapseVert d k = collapseVert d u then none
        else G ⟨(collapseVert d k, collapseVert d u), h⟩) = some a at ha
      change (if h : collapseVert d k = collapseVert d v then none
        else G ⟨(collapseVert d k, collapseVert d v), h⟩) = some b at hb
      by_cases h1 : collapseVert d k = collapseVert d u
      · rw [dite_eq_left h1] at ha; cases ha
      · rw [dite_eq_right h1] at ha
        by_cases h2 : collapseVert d k = collapseVert d v
        · rw [dite_eq_left h2] at hb; cases hb
        · rw [dite_eq_right h2] at hb
          exact Or.inr ⟨collapseVert d k, h1, h2, a, b, ha, hb, hab⟩
  | dirLooped =>
    rcases hdist.2 with ⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩
    · simp only [dupVertex] at ha hb
      exact Or.inl ⟨collapseVert d k, a, b, ha, hb, hab⟩
    · simp only [dupVertex] at ha hb
      exact Or.inr ⟨collapseVert d k, a, b, ha, hb, hab⟩

/-- **CKNCG Corollary 4.12:** Vertex duplication cannot increase distinguishability. -/
theorem cor4_12_dupVertex_Dnum_le {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (d : Fin n) :
    Dnum (dupVertex G d) ≤ Dnum G := by
  obtain ⟨S, hS⟩ := (distGraph (dupVertex G d)).exists_isNClique_cliqueNum
  have hinj : Set.InjOn (collapseVert d) (S : Set (Fin (n + 1))) := by
    intro u hu v hv heq
    by_contra huv
    have hpair := (collapseVert_eq_iff d u v huv).mp heq
    have hadj : Distinguishable (dupVertex G d) u v := hS.isClique hu hv huv
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_distinguishable_dup_pair G d hadj
    · exact not_distinguishable_dup_pair G d (distinguishable_symm _ hadj)
  have hcl : (distGraph G).IsClique (S.image (collapseVert d)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg (collapseVert d) h)
    exact distinguishable_collapse_of_dupVertex G d hxy (hS.isClique hu hv huv)
  calc Dnum (dupVertex G d)
      = S.card := hS.card_eq.symm
    _ = (S.image (collapseVert d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Dnum G := hcl.card_le_cliqueNum

/-- Empirical label count `N_a(G)`. -/
def labelCount {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (a : Fin q) : ℕ :=
  (Finset.univ.filter fun e : Slot m n => G e = some a).card

theorem sum_labelCount {m : GraphModel} {n q : ℕ} (G : LGraph m n q) :
    ∑ a : Fin q, labelCount G a = (edgeSet G).card := by
  classical
  have h1 : (edgeSet G) = Finset.univ.biUnion (fun a : Fin q =>
      Finset.univ.filter fun e : Slot m n => G e = some a) := by
    ext e
    simp only [mem_edgeSet, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    cases h : G e with
    | none => simp
    | some a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  rw [h1, Finset.card_biUnion]
  · rfl
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha] at hb
    exact hab (Option.some.inj hb)

/-- Empirical edge-label distribution `p_G(a) = N_a(G) / |E(G)|`. -/
noncomputable def empDist {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (a : Fin q) : ℝ :=
  (labelCount G a : ℝ) / ((edgeSet G).card : ℝ)

theorem empDist_nonneg {m : GraphModel} {n q : ℕ} (G : LGraph m n q) (a : Fin q) :
    0 ≤ empDist G a := by
  unfold empDist
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sum_empDist {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (hne : (edgeSet G).Nonempty) :
    ∑ a : Fin q, empDist G a = 1 := by
  unfold empDist
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_labelCount]
  have hpos : ((edgeSet G).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)
  exact mul_inv_cancel₀ hpos

/-- Relabeled graph `G_r = (V, E, l_r)` on the fixed edge set `edgeSet G`. -/
def relabelGraph {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (lr : {e : Slot m n // e ∈ edgeSet G} → Fin q) : LGraph m n q :=
  fun e => if h : e ∈ edgeSet G then some (lr ⟨e, h⟩) else none

/-- Product probability weight `P_G(l_r) = ∏_{e ∈ E(G)} p_G(l_r(e))`. -/
noncomputable def relabelProb {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (lr : {e : Slot m n // e ∈ edgeSet G} → Fin q) : ℝ :=
  ∏ e : {e : Slot m n // e ∈ edgeSet G}, empDist G (lr e)

theorem relabelProb_nonneg {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (lr : {e : Slot m n // e ∈ edgeSet G} → Fin q) :
    0 ≤ relabelProb G lr :=
  Finset.prod_nonneg fun e _ => empDist_nonneg G (lr e)

theorem sum_relabelProb {m : GraphModel} {n q : ℕ} (G : LGraph m n q)
    (hne : (edgeSet G).Nonempty) :
    ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q, relabelProb G lr = 1 := by
  unfold relabelProb
  rw [← Fintype.prod_sum]
  simp [sum_empDist G hne]

/-- Expected distinguishability `⟨D(G)⟩` (CKNCG Def. 4.14; `1` if `E(G) = ∅`). -/
noncomputable def expectedD {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℝ :=
  if (edgeSet G).Nonempty then
    ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q,
      relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ)
  else 1

theorem one_le_expectedD {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n) (G : LGraph m n q) :
    1 ≤ expectedD G := by
  unfold expectedD
  split_ifs with hne
  · calc (1 : ℝ)
        = ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q, relabelProb G lr * 1 := by
            simp [sum_relabelProb G hne]
      _ ≤ ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q,
            relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ) := by
          refine Finset.sum_le_sum fun lr _ => ?_
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast one_le_Dnum hn (relabelGraph G lr))
            (relabelProb_nonneg G lr)
  · exact le_rfl

theorem expectedD_le_card {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n) (G : LGraph m n q) :
    expectedD G ≤ (n : ℝ) := by
  unfold expectedD
  split_ifs with hne
  · calc ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q,
            relabelProb G lr * (Dnum (relabelGraph G lr) : ℝ)
        ≤ ∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q, relabelProb G lr * (n : ℝ) := by
          refine Finset.sum_le_sum fun lr _ => ?_
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast Dnum_le_card (relabelGraph G lr))
            (relabelProb_nonneg G lr)
      _ = (∑ lr : {e : Slot m n // e ∈ edgeSet G} → Fin q, relabelProb G lr) * (n : ℝ) := by
          rw [Finset.sum_mul]
      _ = (n : ℝ) := by rw [sum_relabelProb G hne, one_mul]
  · exact_mod_cast hn

/-- Distinguishability deviation `Δ(G) := D(G) - ⟨D(G)⟩`. -/
noncomputable def distDev {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : ℝ :=
  (Dnum G : ℝ) - expectedD G

/-- Conjecture 4.15 condition `G ∈ U_n`: average expected distinguishability increases. -/
def inUn {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  (1 / (n : ℝ)) * ∑ d : Fin n, expectedD (dupVertex G d) - expectedD G > 0

/-- Stronger pointwise condition `G ∈ U_n^pt`: every vertex duplication pushes `⟨D⟩` above `n`. -/
def inUnPt {m : GraphModel} {n q : ℕ} (G : LGraph m n q) : Prop :=
  ∀ d : Fin n, expectedD (dupVertex G d) > (n : ℝ) ∧ (n : ℝ) ≥ expectedD G

theorem inUn_of_inUnPt {m : GraphModel} {n q : ℕ} (hn : 1 ≤ n) {G : LGraph m n q}
    (hpt : inUnPt G) : inUn G := by
  unfold inUn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum : (n : ℝ) * expectedD G < ∑ d : Fin n, expectedD (dupVertex G d) := by
    have h1 : ∀ d : Fin n, expectedD G < expectedD (dupVertex G d) := fun d =>
      lt_of_le_of_lt (hpt d).2 (hpt d).1
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    calc (n : ℝ) * expectedD G
        = ∑ _d : Fin n, expectedD G := by simp
      _ < ∑ d : Fin n, expectedD (dupVertex G d) :=
          Finset.sum_lt_sum_of_nonempty hne (fun d _ => h1 d)
  have hdiv : expectedD G < (1 / (n : ℝ)) * ∑ d : Fin n, expectedD (dupVertex G d) := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn_pos]
    linarith
  linarith

/-! ### Symmetric Group Action `S_n` on Edge Slots and Labeled Graphs -/

/-- Action of `π : Perm (Fin n)` on `Slot m n`. -/
def slotAct {m : GraphModel} {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Slot m n) : Slot m n :=
  match m, e with
  | .undirLoopless, e =>
      ⟨e.1.map π, fun h => e.2 ((Sym2.isDiag_map π.injective).mp h)⟩
  | .undirLooped, e => e.map π
  | .dirLoopless, e => ⟨(π e.1.1, π e.1.2), fun h => e.2 (π.injective h)⟩
  | .dirLooped, e => (π e.1, π e.2)

theorem slotAct_one {m : GraphModel} {n : ℕ} (e : Slot m n) :
    slotAct (1 : Equiv.Perm (Fin n)) e = e := by
  cases m with
  | undirLoopless =>
    apply Subtype.ext
    simp [slotAct]
  | undirLooped =>
    simp [slotAct]
  | dirLoopless =>
    apply Subtype.ext
    ext <;> rfl
  | dirLooped =>
    ext <;> rfl

theorem slotAct_mul {m : GraphModel} {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (e : Slot m n) :
    slotAct (π₁ * π₂) e = slotAct π₁ (slotAct π₂ e) := by
  cases m with
  | undirLoopless =>
    apply Subtype.ext
    change e.1.map (π₁ ∘ π₂) = (e.1.map π₂).map π₁
    rw [Sym2.map_map]
  | undirLooped =>
    change e.map (π₁ ∘ π₂) = (e.map π₂).map π₁
    rw [Sym2.map_map]
  | dirLoopless =>
    apply Subtype.ext
    ext <;> rfl
  | dirLooped =>
    ext <;> rfl

instance instMulActionSlot (m : GraphModel) (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (Slot m n) where
  smul := slotAct
  one_smul := fun e => match m, e with
    | .undirLoopless, e =>
        Subtype.ext (Eq.trans (congrArg (fun f => Sym2.map f e.1) Equiv.Perm.coe_one)
          (congrFun Sym2.map_id e.1))
    | .undirLooped, e =>
        Eq.trans (congrArg (fun f => Sym2.map f e) Equiv.Perm.coe_one)
          (congrFun Sym2.map_id e)
    | .dirLoopless, _ => rfl
    | .dirLooped, _ => rfl
  mul_smul := fun π₁ π₂ e => match m, e with
    | .undirLoopless, e =>
        Subtype.ext (Eq.trans (congrArg (fun f => Sym2.map f e.1) (Equiv.Perm.coe_mul π₁ π₂))
          (Sym2.map_map (g := π₁) (f := π₂) e.1).symm)
    | .undirLooped, e =>
        Eq.trans (congrArg (fun f => Sym2.map f e) (Equiv.Perm.coe_mul π₁ π₂))
          (Sym2.map_map (g := π₁) (f := π₂) e).symm
    | .dirLoopless, _ => rfl
    | .dirLooped, _ => rfl

/-- Left action of `S_n` on `LGraph m n q`: `(π • G) e = G (slotAct π⁻¹ e)`. -/
def smulGraph {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n)) (G : LGraph m n q) :
    LGraph m n q :=
  fun e => G (slotAct π⁻¹ e)

instance instMulActionLGraph (m : GraphModel) (n q : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (LGraph m n q) where
  smul := smulGraph
  one_smul G := funext fun e =>
    congrArg G (Eq.trans (congrArg (fun σ => slotAct σ e) inv_one)
      ((instMulActionSlot m n).one_smul e))
  mul_smul π₁ π₂ G := funext fun e =>
    congrArg G (Eq.trans (congrArg (fun σ => slotAct σ e) (mul_inv_rev π₁ π₂))
      ((instMulActionSlot m n).mul_smul π₂⁻¹ π₁⁻¹ e))

theorem smul_eq_smulGraph {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) :
    π • G = smulGraph π G := rfl

theorem smul_apply_slot {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (e : Slot m n) :
    (π • G) (slotAct π e) = G e := by
  change G (slotAct π⁻¹ (slotAct π e)) = G e
  rw [← slotAct_mul, inv_mul_cancel, slotAct_one]

theorem distinguishable_smul_iff {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (u v : Fin n) :
    Distinguishable (π • G) (π u) (π v) ↔ Distinguishable G u v := by
  have hne : π u ≠ π v ↔ u ≠ v := π.injective.ne_iff
  refine and_congr hne ?_
  rw [smul_eq_smulGraph]
  cases m with
  | undirLoopless =>
    constructor
    · rintro ⟨k, huk, hvk, a, b, ha, hb, hab⟩
      have huk' : ¬ (s(u, π⁻¹ k)).IsDiag := fun hdiag => by
        apply huk
        have := (sym2_map_isDiag_iff π.injective s(u, π⁻¹ k)).mpr hdiag
        simpa [Sym2.map_mk] using this
      have hvk' : ¬ (s(v, π⁻¹ k)).IsDiag := fun hdiag => by
        apply hvk
        have := (sym2_map_isDiag_iff π.injective s(v, π⁻¹ k)).mpr hdiag
        simpa [Sym2.map_mk] using this
      refine ⟨π⁻¹ k, huk', hvk', a, b, ?_, ?_, hab⟩
      · simpa [smulGraph, slotAct, Sym2.map_mk] using ha
      · simpa [smulGraph, slotAct, Sym2.map_mk] using hb
    · rintro ⟨k, huk, hvk, a, b, ha, hb, hab⟩
      have huk' : ¬ (s(π u, π k)).IsDiag := fun h =>
        huk ((sym2_map_isDiag_iff π.injective s(u, k)).mp (by simpa [Sym2.map_mk] using h))
      have hvk' : ¬ (s(π v, π k)).IsDiag := fun h =>
        hvk ((sym2_map_isDiag_iff π.injective s(v, k)).mp (by simpa [Sym2.map_mk] using h))
      refine ⟨π k, huk', hvk', a, b, ?_, ?_, hab⟩
      · simpa [smulGraph, slotAct, Sym2.map_mk] using ha
      · simpa [smulGraph, slotAct, Sym2.map_mk] using hb
  | undirLooped =>
    constructor
    · rintro ⟨k, a, b, ha, hb, hab⟩
      refine ⟨π⁻¹ k, a, b, ?_, ?_, hab⟩
      · simpa [smulGraph, slotAct, Sym2.map_mk] using ha
      · simpa [smulGraph, slotAct, Sym2.map_mk] using hb
    · rintro ⟨k, a, b, ha, hb, hab⟩
      refine ⟨π k, a, b, ?_, ?_, hab⟩
      · simpa [smulGraph, slotAct, Sym2.map_mk] using ha
      · simpa [smulGraph, slotAct, Sym2.map_mk] using hb
  | dirLoopless =>
    constructor
    · rintro (⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩)
      · refine Or.inl ⟨π⁻¹ k, fun h => huk (by simpa using congrArg π h),
          fun h => hvk (by simpa using congrArg π h), a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
      · refine Or.inr ⟨π⁻¹ k, fun h => hku (by simpa using congrArg π h),
          fun h => hkv (by simpa using congrArg π h), a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
    · rintro (⟨k, huk, hvk, a, b, ha, hb, hab⟩ | ⟨k, hku, hkv, a, b, ha, hb, hab⟩)
      · refine Or.inl ⟨π k, π.injective.ne huk, π.injective.ne hvk, a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
      · refine Or.inr ⟨π k, π.injective.ne hku, π.injective.ne hkv, a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
  | dirLooped =>
    constructor
    · rintro (⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩)
      · refine Or.inl ⟨π⁻¹ k, a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
      · refine Or.inr ⟨π⁻¹ k, a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
    · rintro (⟨k, a, b, ha, hb, hab⟩ | ⟨k, a, b, ha, hb, hab⟩)
      · refine Or.inl ⟨π k, a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb
      · refine Or.inr ⟨π k, a, b, ?_, ?_, hab⟩
        · simpa [smulGraph, slotAct] using ha
        · simpa [smulGraph, slotAct] using hb

theorem Dnum_le_Dnum_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) :
    Dnum G ≤ Dnum (π • G) := by
  obtain ⟨S, hS⟩ := (distGraph G).exists_isNClique_cliqueNum
  have hcl : (distGraph (π • G)).IsClique (S.image π) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h => hxy (congrArg π h)
    exact (distinguishable_smul_iff π G u v).mpr (hS.isClique hu hv huv)
  calc Dnum G
      = S.card := hS.card_eq.symm
    _ = (S.image π).card := (Finset.card_image_of_injective S π.injective).symm
    _ ≤ Dnum (π • G) := hcl.card_le_cliqueNum

theorem Dnum_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n)) (G : LGraph m n q) :
    Dnum (π • G) = Dnum G := by
  apply le_antisymm
  · have h := Dnum_le_Dnum_smul π⁻¹ (π • G)
    rwa [inv_smul_smul] at h
  · exact Dnum_le_Dnum_smul π G

theorem mem_edgeSet_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (s : Slot m n) :
    s ∈ edgeSet (π • G) ↔ slotAct π⁻¹ s ∈ edgeSet G := by
  simp [mem_edgeSet, smul_eq_smulGraph, smulGraph]

theorem card_edgeSet_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) :
    (edgeSet (π • G)).card = (edgeSet G).card := by
  let e : {s : Slot m n // s ∈ edgeSet G} ≃ {s : Slot m n // s ∈ edgeSet (π • G)} :=
    { toFun := fun s => ⟨slotAct π s.1, by
        rw [mem_edgeSet, smul_apply_slot]
        exact mem_edgeSet.mp s.2⟩
      invFun := fun s => ⟨slotAct π⁻¹ s.1, (mem_edgeSet_smul π G s.1).mp s.2⟩
      left_inv := fun s => Subtype.ext (by dsimp; rw [← slotAct_mul, inv_mul_cancel, slotAct_one])
      right_inv := fun s => Subtype.ext (by dsimp; rw [← slotAct_mul, mul_inv_cancel, slotAct_one]) }
  simpa using (Fintype.card_congr e).symm

theorem labelCount_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (a : Fin q) :
    labelCount (π • G) a = labelCount G a := by
  let e : {s : Slot m n // G s = some a} ≃ {s : Slot m n // (π • G) s = some a} :=
    { toFun := fun s => ⟨slotAct π s.1, by rw [smul_apply_slot]; exact s.2⟩
      invFun := fun s => ⟨slotAct π⁻¹ s.1, s.2⟩
      left_inv := fun s => Subtype.ext (by dsimp; rw [← slotAct_mul, inv_mul_cancel, slotAct_one])
      right_inv := fun s => Subtype.ext (by dsimp; rw [← slotAct_mul, mul_inv_cancel, slotAct_one]) }
  unfold labelCount
  simpa only [Fintype.card_subtype] using (Fintype.card_congr e).symm

theorem empDist_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (a : Fin q) :
    empDist (π • G) a = empDist G a := by
  unfold empDist
  rw [labelCount_smul, card_edgeSet_smul]

theorem expectedD_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) :
    expectedD (π • G) = expectedD G := by
  unfold expectedD
  have hne_iff : (edgeSet (π • G)).Nonempty ↔ (edgeSet G).Nonempty := by
    rw [← Finset.card_pos, ← Finset.card_pos, card_edgeSet_smul]
  by_cases hG : (edgeSet G).Nonempty
  · have hπG : (edgeSet (π • G)).Nonempty := hne_iff.mpr hG
    simp only [hG, hπG, ↓reduceIte]
    let eSlot : {s : Slot m n // s ∈ edgeSet G} ≃ {s : Slot m n // s ∈ edgeSet (π • G)} :=
      { toFun := fun s => ⟨slotAct π s.1, by
          rw [mem_edgeSet, smul_apply_slot]
          exact mem_edgeSet.mp s.2⟩
        invFun := fun s => ⟨slotAct π⁻¹ s.1, (mem_edgeSet_smul π G s.1).mp s.2⟩
        left_inv := fun s => Subtype.ext (by dsimp; rw [← slotAct_mul, inv_mul_cancel, slotAct_one])
        right_inv := fun s => Subtype.ext (by dsimp; rw [← slotAct_mul, mul_inv_cancel, slotAct_one]) }
    let eFun : ({s : Slot m n // s ∈ edgeSet G} → Fin q) ≃
        ({s : Slot m n // s ∈ edgeSet (π • G)} → Fin q) :=
      Equiv.arrowCongr eSlot (Equiv.refl (Fin q))
    rw [← Equiv.sum_comp eFun]
    refine Finset.sum_congr rfl fun lr _ => ?_
    have hprob : relabelProb (π • G) (eFun lr) = relabelProb G lr := by
      unfold relabelProb
      rw [← Equiv.prod_comp eSlot]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [empDist_smul]
      change empDist G (lr (eSlot.symm (eSlot s))) = empDist G (lr s)
      rw [eSlot.symm_apply_apply]
    have hgraph : relabelGraph (π • G) (eFun lr) = π • relabelGraph G lr := by
      funext s
      change (if h : s ∈ edgeSet (π • G) then some (eFun lr ⟨s, h⟩) else none) =
        (if h' : slotAct π⁻¹ s ∈ edgeSet G then some (lr ⟨slotAct π⁻¹ s, h'⟩) else none)
      have hmem := mem_edgeSet_smul π G s
      by_cases hs : s ∈ edgeSet (π • G)
      · have hs' : slotAct π⁻¹ s ∈ edgeSet G := hmem.mp hs
        simp [hs, hs', eFun, eSlot]
      · have hs' : slotAct π⁻¹ s ∉ edgeSet G := fun h => hs (hmem.mpr h)
        simp [hs, hs']
    rw [hprob, hgraph, Dnum_smul]
  · have hπG : ¬ (edgeSet (π • G)).Nonempty := fun h => hG (hne_iff.mp h)
    simp [hG, hπG]

/-- Extend a permutation `π : Perm (Fin n)` to `Perm (Fin (n + 1))` fixing `Fin.last n`. -/
def extendPermLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (π i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i => (π⁻¹ i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i => by simp)
  right_inv := Fin.lastCases (by simp) (fun i => by simp)

@[simp]
theorem collapseVert_extendPermLast_symm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n)
    (i : Fin (n + 1)) :
    collapseVert d ((extendPermLast π)⁻¹ i) = π⁻¹ (collapseVert (π d) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [extendPermLast, Equiv.Perm.inv_def]
  · simp [extendPermLast, Equiv.Perm.inv_def]

theorem dupVertex_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (d : Fin n) :
    dupVertex (π • G) (π d) = extendPermLast π • dupVertex G d := by
  funext e
  rw [smul_eq_smulGraph, smul_eq_smulGraph]
  let πinv : Equiv.Perm (Fin n) := π⁻¹
  let πextInv : Equiv.Perm (Fin (n + 1)) := (extendPermLast π)⁻¹
  cases m with
  | undirLoopless =>
    change (let e' := e.1.map (collapseVert (π d))
            if h : e'.IsDiag then none else smulGraph π G ⟨e', h⟩) =
           (let e'' := (e.1.map πextInv).map (collapseVert d)
            if h'' : e''.IsDiag then none else G ⟨e'', h''⟩)
    have hmap : (e.1.map πextInv).map (collapseVert d) =
        (e.1.map (collapseVert (π d))).map πinv := by
      rw [Sym2.map_map, Sym2.map_map]
      congr 1
      funext i
      exact collapseVert_extendPermLast_symm π d i
    simp only [hmap]
    have hdiag : ((e.1.map (collapseVert (π d))).map πinv).IsDiag ↔
        (e.1.map (collapseVert (π d))).IsDiag :=
      sym2_map_isDiag_iff πinv.injective _
    by_cases hd : (e.1.map (collapseVert (π d))).IsDiag
    · simp [hd, hdiag.mpr hd]
    · have hd' : ¬ ((e.1.map (collapseVert (π d))).map πinv).IsDiag := fun h => hd (hdiag.mp h)
      simp only [hd, hd', ↓reduceDIte]
      rfl
  | undirLooped =>
    change G ((e.map (collapseVert (π d))).map πinv) =
      G ((e.map πextInv).map (collapseVert d))
    rw [Sym2.map_map, Sym2.map_map]
    congr 2
    funext i
    exact (collapseVert_extendPermLast_symm π d i).symm
  | dirLoopless =>
    change (if h : collapseVert (π d) e.1.1 = collapseVert (π d) e.1.2 then none
            else smulGraph π G ⟨(collapseVert (π d) e.1.1, collapseVert (π d) e.1.2), h⟩) =
           (if h' : collapseVert d (πextInv e.1.1) =
              collapseVert d (πextInv e.1.2) then none
            else G ⟨(collapseVert d (πextInv e.1.1),
              collapseVert d (πextInv e.1.2)), h'⟩)
    have h1 : collapseVert d (πextInv e.1.1) = πinv (collapseVert (π d) e.1.1) :=
      collapseVert_extendPermLast_symm π d e.1.1
    have h2 : collapseVert d (πextInv e.1.2) = πinv (collapseVert (π d) e.1.2) :=
      collapseVert_extendPermLast_symm π d e.1.2
    simp only [h1, h2]
    have heq : πinv (collapseVert (π d) e.1.1) = πinv (collapseVert (π d) e.1.2) ↔
        collapseVert (π d) e.1.1 = collapseVert (π d) e.1.2 :=
      πinv.injective.eq_iff
    by_cases hd : collapseVert (π d) e.1.1 = collapseVert (π d) e.1.2
    · simp [hd]
    · have hd' : πinv (collapseVert (π d) e.1.1) ≠ πinv (collapseVert (π d) e.1.2) :=
        fun h => hd (heq.mp h)
      simp only [hd, hd', ↓reduceDIte]
      rfl
  | dirLooped =>
    change G (πinv (collapseVert (π d) e.1), πinv (collapseVert (π d) e.2)) =
      G (collapseVert d (πextInv e.1), collapseVert d (πextInv e.2))
    rw [collapseVert_extendPermLast_symm, collapseVert_extendPermLast_symm]

theorem expectedD_dupVertex_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n))
    (G : LGraph m n q) (d : Fin n) :
    expectedD (dupVertex (π • G) (π d)) = expectedD (dupVertex G d) := by
  rw [dupVertex_smul, expectedD_smul]

theorem inUn_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n)) (G : LGraph m n q) :
    inUn (π • G) ↔ inUn G := by
  unfold inUn
  rw [expectedD_smul]
  have hsum : ∑ d : Fin n, expectedD (dupVertex (π • G) d) =
      ∑ d : Fin n, expectedD (dupVertex G d) := by
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun d _ => expectedD_dupVertex_smul π G d
  rw [hsum]

theorem inUnPt_smul {m : GraphModel} {n q : ℕ} (π : Equiv.Perm (Fin n)) (G : LGraph m n q) :
    inUnPt (π • G) ↔ inUnPt G := by
  unfold inUnPt
  rw [expectedD_smul]
  constructor
  · intro h d
    simpa [expectedD_dupVertex_smul] using h (π d)
  · intro h d
    have h1 := h (π⁻¹ d)
    have h2 := expectedD_dupVertex_smul π G (π⁻¹ d)
    have h3 : π (π⁻¹ d) = d := π.apply_symm_apply d
    rw [h3] at h2
    rwa [h2]

/-- Unlabeled graph ensemble `G̃_n := G_n / S_n` of label-preserving isomorphism classes. -/
abbrev UnlabeledGraph (m : GraphModel) (n q : ℕ) :=
  Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (LGraph m n q))

open scoped Classical in
/-- Cardinality of `U_n` in the labeled ensemble `G_n`. -/
noncomputable def labeledUnCard (m : GraphModel) (n q : ℕ) : ℕ :=
  (Finset.univ.filter fun G : LGraph m n q => inUn G).card

/-- Cardinality of `U_n^pt` in the labeled ensemble `G_n`. -/
noncomputable def labeledUnPtCard (m : GraphModel) (n q : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun G : LGraph m n q => inUnPt G).card

end CrawfordKahrlGedeon
