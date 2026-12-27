module

public import BinaryUpcycle.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-
Copyright (c) 2026 Tomás Correia.
Released under MIT license (adapted from Apache 2.0 original).
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace BinaryUpcycle

open Relation (ReflTransGen)

local instance {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → Prop) [DecidablePred p] : Decidable (∃! a, p a) :=
  decidable_of_iff (∃ a, p a ∧ ∀ b, p b → b = a) Iff.rfl

/-- Explicit order-4 witness (Fillmore et al., Example 8.5). -/
theorem order4_isUpcycle : IsUpcycle 4 base4 := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · unfold Covers
    decide +kernel

/-- Fillmore et al., Example 8.5. -/
theorem order4 : ExistsUpcycle 4 :=
  ⟨8, by decide, base4, order4_isUpcycle⟩

/-- The eight contexts in the base-case table of Correia, §3. -/
def baseLabel (a : Fin 8) : Word 7 :=
  fun i => ((![1, 8, 9, 10, 13, 24, 45, 77] : Fin 8 → ℕ) a).testBit (6 - i.val)

/-- The seven edges of the order-eight spanning tree, with zero-based labels. -/
def baseTree : List (Fin 7 × Fin 8 × Fin 8) :=
  [(0, 4, 7), (1, 4, 6), (2, 1, 5), (3, 0, 2), (4, 2, 4), (5, 1, 3), (6, 2, 1)]

def baseEdge (j : Fin 7) (a b : Fin 8) : Prop :=
  (j, a, b) ∈ baseTree ∨ (j, b, a) ∈ baseTree

instance (j : Fin 7) (a b : Fin 8) : Decidable (baseEdge j a b) := by
  unfold baseEdge
  infer_instance

abbrev BaseStep (a b : Fin 8) := ∃ j, baseEdge j a b

private theorem basePath (a : Fin 8) : ReflTransGen BaseStep 0 a := by
  have p2 : ReflTransGen BaseStep 0 2 := .single ⟨3, by decide⟩
  have p1 : ReflTransGen BaseStep 0 1 := p2.tail ⟨6, by decide⟩
  have p4 : ReflTransGen BaseStep 0 4 := p2.tail ⟨4, by decide⟩
  fin_cases a
  · exact .refl
  · exact p1
  · exact p2
  · exact p1.tail ⟨5, by decide⟩
  · exact p4
  · exact p1.tail ⟨2, by decide⟩
  · exact p4.tail ⟨1, by decide⟩
  · exact p4.tail ⟨0, by decide⟩

theorem baseConnected (a b : Fin 8) : ReflTransGen BaseStep a b := by
  have reverse {a b : Fin 8} (h : ReflTransGen BaseStep a b) : ReflTransGen BaseStep b a := by
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨j, hj⟩ := h
      exact ih.head ⟨j, hj.symm⟩
  exact (reverse (basePath a)).trans (basePath b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem baseMatching : Matching baseLabel := by
  unfold Matching Hit
  decide +kernel

/-- The order-eight seed, with the register matching and tree labels checked
by finite kernel reduction. -/
def order8 : Seed 7 (Fin 8) where
  label := baseLabel
  inj := by
    change ∀ a b, baseLabel a = baseLabel b → a = b
    decide +kernel
  matching := baseMatching
  edge := baseEdge
  edge_flip := by
    suffices h : ∀ j a b, baseEdge j a b → baseLabel b = toggle j (baseLabel a) from
      fun {j a b} hs => h j a b hs
    decide +kernel
  edge_symm := fun h => h.symm
  connected := baseConnected
  spans := by decide +kernel
  leaf := 0
  neighbor := 2
  leafCoord := 3
  leafEdge := by decide
  leaf_unique := by
    suffices h : ∀ j b, baseEdge j 0 b → j = 3 ∧ b = 2 from
      fun {j b} hs => h j b hs
    decide +kernel

end BinaryUpcycle
