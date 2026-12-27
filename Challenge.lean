module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Exact Topological Inducibility of `E_6^3` and Disproof of the Arity-Dependence Conjecture

This module states Theorem 1 and Corollaries 1 and 2 of
[the manuscript](https://doi.org/10.5281/zenodo.25052232), refuting Conjecture 1 of
Czabarka, Dossou-Olory, Szekely, and Wagner (*Discrete Mathematics* 343(2), 2020) for every
`d >= 3` and answering Question 2 of Dossou-Olory and Wagner (*Quaestiones Mathematicae*
42(6), 2019) affirmatively.
-/

@[expose] public section

namespace CzabarkaDaryTree

/-- A finite rooted topological (series-reduced) tree: every internal vertex has
outdegree at least `2`. -/
inductive TopoTree : Type where
  | leaf : TopoTree
  | node (m : ℕ) (hm : 2 ≤ m) (ch : Fin m → TopoTree) : TopoTree

namespace TopoTree

/-- Canonical finite type of leaves of a rooted topological tree (root-to-leaf addresses). -/
@[reducible]
def Leaf : TopoTree → Type
  | .leaf => Unit
  | .node m _ ch => Σ i : Fin m, (ch i).Leaf

instance instFintypeLeaf : (T : TopoTree) → Fintype T.Leaf
  | .leaf => inferInstanceAs (Fintype Unit)
  | .node _ _ ch =>
    letI : ∀ i, Fintype (ch i).Leaf := fun i => instFintypeLeaf (ch i)
    inferInstanceAs (Fintype (Σ i, (ch i).Leaf))

instance instDecidableEqLeaf : (T : TopoTree) → DecidableEq T.Leaf
  | .leaf => inferInstanceAs (DecidableEq Unit)
  | .node _ _ ch =>
    letI : ∀ i, DecidableEq (ch i).Leaf := fun i => instDecidableEqLeaf (ch i)
    inferInstanceAs (DecidableEq (Σ i, (ch i).Leaf))

/-- Number of leaves `|T|`. -/
def leafCount : TopoTree → ℕ
  | .leaf => 1
  | .node _ _ ch => ∑ i, (ch i).leafCount

/-- A `d`-ary tree has every internal vertex of outdegree in `{2, ..., d}`. -/
def IsDAry (d : ℕ) : TopoTree → Prop
  | .leaf => True
  | .node m _ ch => m ≤ d ∧ ∀ i, (ch i).IsDAry d

/-- A strictly `d`-ary tree has every internal vertex of outdegree exactly `d`. -/
def IsStrictlyDAry (d : ℕ) : TopoTree → Prop
  | .leaf => True
  | .node m _ ch => m = d ∧ ∀ i, (ch i).IsStrictlyDAry d

/-- A binary tree is a `2`-ary rooted topological tree. -/
def IsBinary (T : TopoTree) : Prop := T.IsDAry 2

/-- A star is either the single leaf `C_1` or a root with `k >= 2` leaf children `C_k`. -/
def IsStar : TopoTree → Prop
  | .leaf => True
  | .node _ _ ch => ∀ i, ch i = .leaf

theorem two_le_two : 2 ≤ 2 := Nat.le_refl 2

theorem two_le_three : 2 ≤ 3 := Nat.le_succ 2

/-- The cherry `C_2`: unique 2-leaf rooted topological tree. -/
def C2 : TopoTree := .node 2 two_le_two (fun _ => .leaf)

/-- The 6-leaf even ternary tree `E_6^3 = (C_2, C_2, C_2)`. -/
def E63 : TopoTree := .node 3 two_le_three (fun _ => .C2)

/-- Unordered rooted tree isomorphism: allows arbitrary permutation of children at
every internal vertex. -/
inductive Iso : TopoTree → TopoTree → Prop where
  | leaf : Iso .leaf .leaf
  | node {m₁ m₂ : ℕ} {h₁ : 2 ≤ m₁} {h₂ : 2 ≤ m₂}
      {ch₁ : Fin m₁ → TopoTree} {ch₂ : Fin m₂ → TopoTree}
      (e : Fin m₁ ≃ Fin m₂)
      (hch : ∀ i : Fin m₁, Iso (ch₁ i) (ch₂ (e i))) :
      Iso (.node m₁ h₁ ch₁) (.node m₂ h₂ ch₂)

/-- Projection of a leaf subset `S` of a node into its `i`-th root branch. -/
def proj {m : ℕ} {ch : Fin m → TopoTree}
    (S : Finset (Σ i : Fin m, (ch i).Leaf)) (i : Fin m) : Finset (ch i).Leaf :=
  Finset.univ.filter (fun x => ⟨i, x⟩ ∈ S)

/-- Set of root-branch indices that contain at least one leaf of `S`. -/
def active {m : ℕ} {ch : Fin m → TopoTree}
    (S : Finset (Σ i : Fin m, (ch i).Leaf)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (proj S i).Nonempty)

/-- Leaf-induced subtree `T[S]` (returning `none` when `S = ∅`), obtained by
descending to `lca_T(S)` and suppressing all outdegree-1 vertices. -/
def restrictOpt : (T : TopoTree) → Finset T.Leaf → Option TopoTree
  | .leaf, S => if S.Nonempty then some .leaf else none
  | .node _ _ ch, S =>
    let A := active S
    if h0 : A.card = 0 then none
    else if h1 : A.card = 1 then
      let i := (A.orderEmbOfFin h1) ⟨0, Nat.zero_lt_one⟩
      restrictOpt (ch i) (proj S i)
    else
      let e := A.orderEmbOfFin rfl
      some (.node A.card
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero h0) (Ne.symm h1)))
        (fun j => (restrictOpt (ch (e j)) (proj S (e j))).getD .leaf))

open scoped Classical in
/-- Number of `|D|`-element leaf subsets of `T` whose leaf-induced subtree is
isomorphic to `D`. -/
noncomputable def copyCount (D T : TopoTree) : ℕ :=
  ((Finset.univ : Finset T.Leaf).powersetCard D.leafCount |>.filter
    (fun S => ∃ t, T.restrictOpt S = some t ∧ t.Iso D)).card

/-- Induced subtree density `gamma(D, T) = c(D, T) / choose(|T|, |D|)`. -/
noncomputable def density (D T : TopoTree) : ℝ :=
  (copyCount D T : ℝ) / (Nat.choose T.leafCount D.leafCount : ℝ)

end TopoTree

/-- Complete ternary tree `T_h^(3)` of height `h` (`3^h` leaves). -/
def completeTernary (h : ℕ) : TopoTree :=
  Nat.rec .leaf (fun _ t => .node 3 TopoTree.two_le_three (fun _ => t)) h

/-- Filter of finite rooted topological trees satisfying predicate `P` with leaf count
tending to infinity. -/
def treeFilter (P : TopoTree → Prop) : Filter TopoTree :=
  Filter.comap TopoTree.leafCount Filter.atTop ⊓ Filter.principal {T | P T}

/-- Inducibility of pattern tree `D` over host trees satisfying `P`, defined literally as
`limsup_{|T| -> infinity, P(T)} gamma(D, T)`. -/
noncomputable def inducibilityClass (P : TopoTree → Prop) (D : TopoTree) : ℝ :=
  Filter.limsup (TopoTree.density D) (treeFilter P)

/-- Strictly `d`-ary inducibility `i_d(D)`. -/
noncomputable def strictInducibility (d : ℕ) (D : TopoTree) : ℝ :=
  inducibilityClass (TopoTree.IsStrictlyDAry d) D

/-- `d`-ary inducibility `I_d(D)`. -/
noncomputable def dAryInducibility (d : ℕ) (D : TopoTree) : ℝ :=
  inducibilityClass (TopoTree.IsDAry d) D

/-- Unrestricted topological inducibility `J(D)`. -/
noncomputable def topoInducibility (D : TopoTree) : ℝ :=
  inducibilityClass (fun _ => True) D

end CzabarkaDaryTree

open CzabarkaDaryTree

set_option warn.sorry false

/-- Theorem 1(a): Universal copy-count bound `5808 * c(E_6^3, T) <= |T|^6 - |T|` for every
finite rooted topological tree `T`, strict for `|T| >= 2`. -/
theorem czabarka_univ_copyCount_bound (T : TopoTree) :
    5808 * TopoTree.copyCount .E63 T ≤ T.leafCount ^ 6 - T.leafCount ∧
    (TopoTree.copyCount .E63 T : ℝ) ≤ ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808 ∧
    (2 ≤ T.leafCount →
      (TopoTree.copyCount .E63 T : ℝ) < ((T.leafCount : ℝ) ^ 6 - (T.leafCount : ℝ)) / 5808) := by
  sorry

/-- Theorem 1(b): Exact closed-form copy count, `O(3^(-2h))` asymptotic density expansion,
and limit `15/121` of `E_6^3` in the complete ternary trees `T_h^(3)`. -/
theorem czabarka_completeTernary_exact_and_asymp :
    (∀ h : ℕ,
      let n : ℝ := (3 : ℝ) ^ h
      (TopoTree.copyCount .E63 (completeTernary h) : ℝ) =
        (n ^ 6 - n) / 5808 - (n ^ 5 - n) / 640 + (n ^ 4 - n) / 208 - (n ^ 3 - n) / 192) ∧
    ((fun h : ℕ => TopoTree.density .E63 (completeTernary h) -
      (15 / 121 + (711 / 968) * (3 : ℝ) ^ (-(h : ℤ))))
      =O[Filter.atTop] (fun h : ℕ => (3 : ℝ) ^ (-(2 * (h : ℤ))))) ∧
    Filter.Tendsto (fun h : ℕ => TopoTree.density .E63 (completeTernary h))
      Filter.atTop (nhds (15 / 121)) := by
  sorry

/-- Theorem 1(c): For every integer `d >= 3`, the strictly `d`-ary, `d`-ary, and
unrestricted topological inducibilities of `E_6^3` all equal `15/121`. -/
theorem czabarka_inducibility_E63_exact {d : ℕ} (hd : 3 ≤ d) :
    strictInducibility d .E63 = 15 / 121 ∧
    dAryInducibility d .E63 = 15 / 121 ∧
    topoInducibility .E63 = 15 / 121 := by
  sorry

/-- Corollary 1: Refutation of Conjecture 1 of Czabarka, Dossou-Olory, Szekely, and Wagner
(2020) for every fixed arity `d >= 3`. -/
theorem czabarka_disproof_CDSW20_conj1 {d : ℕ} (hd : 3 ≤ d) :
    ¬ (∀ D : TopoTree, D.IsDAry d →
        (∀ k, d ≤ k → strictInducibility k D = strictInducibility d D) →
        D.IsBinary) := by
  sorry

/-- Corollary 2: Affirmative resolution of Question 2 of Dossou-Olory and Wagner (2019):
existence of a non-star, non-binary rooted topological tree with explicitly determined
unrestricted topological inducibility `15/121`. -/
theorem czabarka_affirmative_DW19_question2 :
    ∃ S : TopoTree, ¬ S.IsStar ∧ ¬ S.IsBinary ∧ topoInducibility S = 15 / 121 := by
  sorry
