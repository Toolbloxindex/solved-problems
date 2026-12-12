module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-! Edges have one stored orientation. Their indices are the independent coins. -/
namespace Bunkbed

abbrev Hub := Fin 3
abbrev V (n : ℕ) := Fin (n+1) ⊕ Hub
abbrev Edge (n : ℕ) := V n × V n
abbrev Bed (n : ℕ) := V n × Bool

variable {n : ℕ}

def pt (n i : ℕ) : V n := .inl (Fin.ofNat (n+1) i)
def rankV : V n → ℕ
  | .inl i => i.val
  | .inr h => n + 1 + h.val

def Inc {α : Type} (e : α × α) (x y : α) : Prop :=
  (x = e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.1)

theorem Inc.flip {α : Type} {e : α × α} {x y : α} (h : Inc e x y) : Inc e y x :=
  h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

structure Board (n : ℕ) where
  edges : List (Edge n)
  ordered : ∀ e ∈ edges, rankV e.1 < rankV e.2
  unique : edges.Nodup

abbrev Coins {α : Type} (l : List α) := Fin l.length → Bool
abbrev Sample (G : Board n) := Coins G.edges × Coins G.edges

def Selected (es : List (Edge n)) (f : Coins es) (x y : V n) : Prop :=
  ∃ i, f i = true ∧ Inc (es.get i) x y

def base (G : Board n) : SimpleGraph (V n) where
  Adj x y := ∃ i, Inc (G.edges.get i) x y
  symm := ⟨fun _ _ ⟨i,h⟩ => ⟨i,h.flip⟩⟩
  loopless := by
    constructor
    rintro x ⟨i,h⟩
    have H := G.ordered _ (G.edges.get_mem i)
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [← a, ← b] at H <;> exact lt_irrefl _ H

def Post (v : V n) : Prop := ∃ h, v = .inr h

def Vertical (x y : Bed n) : Prop := x.1 = y.1 ∧ x.2 ≠ y.2 ∧ Post x.1

def Layer (b : Bool) (es : List (Edge n)) (f : Coins es) (x y : Bed n) : Prop :=
  x.2 = b ∧ y.2 = b ∧ Selected es f x.1 y.1

/-- The complete Cartesian product with the two-vertex complete graph. -/
def box (G : Board n) : SimpleGraph (Bed n) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.2 = y.2 ∧ (base G).Adj x.1 y.1)
  symm := by
    constructor
    rintro _ _ (⟨h,k⟩ | ⟨h,k⟩)
    · exact .inl ⟨h.symm, Ne.symm k⟩
    · exact .inr ⟨h.symm,k.symm⟩
  loopless := by
    constructor
    rintro _ (⟨_,h⟩ | ⟨_,h⟩)
    · exact h rfl
    · exact h.ne rfl

def Stack {α : Type} (r s : α → α → Prop) (x y : α) : Prop := r x y ∨ s x y

def OpenAdj (G : Board n) (ω : Sample G) :=
  Stack (Stack Vertical (Layer true G.edges ω.1)) (Layer false G.edges ω.2)

theorem layer_symm {b : Bool} {es : List (Edge n)} {f : Coins es} {x y : Bed n}
    (h : Layer b es f x y) : Layer b es f y x := by
  obtain ⟨p,q,i,k,l⟩ := h
  exact ⟨q,p,i,k,l.flip⟩

theorem vertical_symm {x y : Bed n} (h : Vertical x y) : Vertical y x :=
  ⟨h.1.symm, Ne.symm h.2.1, h.1 ▸ h.2.2⟩

theorem open_sub (G : Board n) (ω : Sample G) {x y : Bed n}
    (h : OpenAdj G ω x y) : (box G).Adj x y := by
  rcases h with ((⟨a,b,_⟩ | ⟨a,b,i,_,e⟩) | ⟨a,b,i,_,e⟩)
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨a.trans b.symm,i,e⟩
  · exact .inr ⟨a.trans b.symm,i,e⟩

def percolated (G : Board n) (ω : Sample G) : SimpleGraph (Bed n) where
  Adj := OpenAdj G ω
  symm := by
    constructor
    rintro x y ((h|h)|h)
    · exact .inl (.inl (vertical_symm h))
    · exact .inl (.inr (layer_symm h))
    · exact .inr (layer_symm h)
  loopless := ⟨fun _ h => (open_sub G ω h).ne rfl⟩

open Relation
open scoped Classical in
noncomputable def hit (p : Prop) : ℕ := if p then 1 else 0

/-- True is the upper layer. The path endpoints are 0 and n. -/
noncomputable def count (G : Board n) (b : Bool) : ℕ :=
  ∑ ω : Sample G, hit (ReflTransGen (percolated G ω).Adj (pt n 0,true) (pt n n,b))

noncomputable def countSame (G : Board n) := count G true
noncomputable def countCross (G : Board n) := count G false

noncomputable def probability (G : Board n) (b : Bool) : ℚ :=
  (count G b : ℚ) / Fintype.card (Sample G)

theorem sample_size (G : Board n) : Fintype.card (Sample G) = 2^(2*G.edges.length) := by
  simp [Sample, Coins, two_mul, pow_add]

def edgeAt (G : Board n) (i : Fin G.edges.length) : (base G).edgeSet :=
  ⟨s((G.edges.get i).1, (G.edges.get i).2), (base G).mem_edgeSet.mpr ⟨i,.inl ⟨rfl,rfl⟩⟩⟩

theorem edge_bijection (G : Board n) : Function.Bijective (edgeAt G) := by
  constructor
  · intro i j h
    apply List.nodup_iff_injective_get.mp G.unique
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨p,q⟩ | ⟨p,q⟩
    · exact Prod.ext p q
    · have h₁ := G.ordered _ (G.edges.get_mem i)
      have h₂ := G.ordered _ (G.edges.get_mem j)
      rw [p,q] at h₁
      exact False.elim (lt_asymm h₁ h₂)
  · rintro ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨i,hi⟩ := (base G).mem_edgeSet.mp h
      exact ⟨i, Subtype.ext (Sym2.eq_iff.mpr hi).symm⟩

theorem edge_count (G : Board n) : Nat.card (base G).edgeSet = G.edges.length := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (edge_bijection G)), Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem probability_lt (G : Board n) (h : countSame G < countCross G) :
    probability G true < probability G false := by
  unfold probability
  rw [sample_size]
  apply div_lt_div_of_pos_right (Nat.cast_lt.mpr h)
  rw [← Nat.cast_zero (R := ℚ), Nat.cast_lt]
  exact Nat.pow_pos (by decide)

end Bunkbed
