module

public import EvoMoranAsymptotics.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}

def inside {Z : Type} [Fintype Z] (f : Z → Fin n) (S : State n) :=
  univ.filter (fun x => f x ∈ S)

structure Frame (X Y : Type) [Fintype X] [Fintype Y] (n m b : ℕ) where
  mp : 1 ≤ m
  bp : 2 ≤ b
  many : Fintype.card X * b ≤ Fintype.card Y
  coord : (X ⊕ X ⊕ Y) ≃ Fin n
  src : Y → X
  dst : Y → X
  localCount : ∀ x, (univ.filter (fun y => src y = x ∨ dst y = x)).card ≤ 100*b
  expansion : ∀ U : Finset X, 2 * U.card ≤ Fintype.card X →
    b * U.card ≤ 2 * (univ.filter (fun y => src y ∈ U ∧ dst y ∉ U)).card
  large : X → Finset X
  fan : X → Finset X
  gears : X → Finset X
  clan : X → Finset X
  large_mem : ∀ x, x ∈ large x
  gears_mem : ∀ x, x ∈ gears x
  clan_mem : ∀ x, x ∈ clan x
  large_sym : ∀ x z, z ∈ large x ↔ x ∈ large z
  fan_sym : ∀ x z, z ∈ fan x ↔ x ∈ gears z
  clan_sym : ∀ x z, z ∈ clan x ↔ x ∈ clan z
  large_size : ∀ x, (large x).card = b^2
  fan_sub : ∀ x, fan x ⊆ large x
  gears_sub : ∀ x, gears x ⊆ large x
  gears_min : ∀ x, b ≤ (gears x).card
  clan_sub : ∀ x, clan x ⊆ gears x
  /- The fields below distinguish a single level for analysis. -/
  active : X → Prop
  fine : X → Finset X
  fine_sub : ∀ x, fine x ⊆ fan x
  fine_active : ∀ x z, z ∈ fine x → active z
  fine_eq : ∀ x, active x → clan x = fine x
  fine_count : ∀ x, m^3 * (fine x).card = b^2
  gear_count : ∀ x, active x → m^2 * (gears x).card = b^2

namespace Frame
variable (F : Frame X Y n m b)

def gate (x : X) := F.coord (.inl x)
def core (x : X) := F.coord (.inr (.inl x))
def low (y : Y) := F.coord (.inr (.inr y))

lemma cases (v : Fin n) : (∃ x, v = F.gate x) ∨ (∃ x, v = F.core x) ∨ (∃ y, v = F.low y) := by
  obtain ⟨x,rfl⟩ := F.coord.surjective v
  rcases x with x|x|y
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr (Or.inl ⟨x,rfl⟩)
  · exact Or.inr (Or.inr ⟨y,rfl⟩)

lemma gi : Function.Injective F.gate := fun _ _ e => Sum.inl.inj (F.coord.injective e)
lemma ci : Function.Injective F.core := fun _ _ e => Sum.inl.inj (Sum.inr.inj (F.coord.injective e))
lemma li : Function.Injective F.low := fun _ _ e => Sum.inr.inj (Sum.inr.inj (F.coord.injective e))
@[simp] lemma gc (x z : X) : F.gate x ≠ F.core z := by simp [gate,core]
@[simp] lemma gl (x : X) (y : Y) : F.gate x ≠ F.low y := by simp [gate,low]
@[simp] lemma cl (x : X) (y : Y) : F.core x ≠ F.low y := by simp [core,low]

@[simp] lemma gc' (x z : X) : F.core x ≠ F.gate z := (F.gc _ _).symm
@[simp] lemma gl' (y : Y) (x : X) : F.low y ≠ F.gate x := (F.gl _ _).symm
@[simp] lemma cl' (y : Y) (x : X) : F.low y ≠ F.core x := (F.cl _ _).symm

def touch : (X ⊕ X ⊕ Y) → (X ⊕ X ⊕ Y) → Prop
| .inl x, .inl z => z ∈ F.large x ∧ z ≠ x
| .inl x, .inr (.inl z) => z ∈ F.fan x
| .inr (.inl z), .inl x => z ∈ F.fan x
| .inr (.inl x), .inr (.inl z) => z ∈ F.clan x ∧ z ≠ x
| .inl x, .inr (.inr y) => F.src y = x ∨ F.dst y = x
| .inr (.inr y), .inl x => F.src y = x ∨ F.dst y = x
| _, _ => False

def graph : Graph n where
  Adj v w := F.touch (F.coord.symm v) (F.coord.symm w)
  symm := by
    constructor
    intro v w
    generalize F.coord.symm v = i, F.coord.symm w = j
    rcases i with x|x|y <;> rcases j with z|z|u <;> simp only [touch] <;> try exact id
    · exact fun h => ⟨(F.large_sym _ _).mp h.1,Ne.symm h.2⟩
    · exact fun h => ⟨(F.clan_sym _ _).mp h.1,Ne.symm h.2⟩
  loopless := by
    constructor
    intro v
    generalize F.coord.symm v = i
    rcases i with x|x|y <;> simp [touch]

@[simp] lemma adjGG (x z) :
    F.graph.Adj (F.gate x) (F.gate z) ↔ z ∈ F.large x ∧ z ≠ x := by simp [graph,gate,touch]
@[simp] lemma adjGC (x z) :
    F.graph.Adj (F.gate x) (F.core z) ↔ z ∈ F.fan x := by simp [graph,gate,core,touch]
@[simp] lemma adjCG (x z) :
    F.graph.Adj (F.core x) (F.gate z) ↔ z ∈ F.gears x := by
  rw [SimpleGraph.adj_comm,F.adjGC,F.fan_sym]
@[simp] lemma adjCC (x z) :
    F.graph.Adj (F.core x) (F.core z) ↔ z ∈ F.clan x ∧ z ≠ x := by simp [graph,core,touch]
@[simp] lemma adjGL (x y) :
    F.graph.Adj (F.gate x) (F.low y) ↔ F.src y = x ∨ F.dst y = x := by simp [graph,gate,low,touch]
@[simp] lemma adjCL (x y) : ¬ F.graph.Adj (F.core x) (F.low y) := by simp [graph,core,low,touch]
@[simp] lemma adjLL (x y) : ¬ F.graph.Adj (F.low x) (F.low y) := by simp [graph,low,touch]

def incident (x : X) := univ.filter (fun y => F.src y = x ∨ F.dst y = x)

lemma hood_gate (x : X) : F.graph.neighborFinset (F.gate x) =
    ((F.large x).erase x).image F.gate ∪ (F.fan x).image F.core ∪
      (F.incident x).image F.low := by
  ext v
  rcases F.cases v with ⟨z,rfl⟩|⟨z,rfl⟩|⟨y,rfl⟩ <;>
    simp [F.gi.eq_iff,F.ci.eq_iff,F.li.eq_iff,incident,and_comm]

lemma hood_core (x : X) : F.graph.neighborFinset (F.core x) =
    (F.gears x).image F.gate ∪ ((F.clan x).erase x).image F.core := by
  ext v
  rcases F.cases v with ⟨z,rfl⟩|⟨z,rfl⟩|⟨y,rfl⟩ <;>
    simp [F.gi.eq_iff,F.ci.eq_iff,and_comm]

lemma hood_low (y : Y) : F.graph.neighborFinset (F.low y) = {F.gate (F.src y),F.gate (F.dst y)} := by
  ext v
  rw [SimpleGraph.mem_neighborFinset,SimpleGraph.adj_comm]
  rcases F.cases v with ⟨z,rfl⟩|⟨z,rfl⟩|⟨x,rfl⟩ <;>
    simp [F.gi.eq_iff,eq_comm]

end Frame
end Amplifier

end EvoMoranAsymptotics
