module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# Hypercube Edge-Slide Connectivity: Challenge Statements

Self-contained definitions of the `n`-dimensional hypercube `Q_n`, its spanning trees,
directional signatures, single edge slides, edge-slide graph connectivity, and irreducible
and quasi-irreducible signatures, together with the main theorems proving Conjecture 8.1 of
Al Fran, Simpson, and Tuffley (*Australas. J. Combin.* 75(3), 2019, 259-295), formalizing
[the manuscript](https://doi.org/10.5281/zenodo.25061832).
-/

@[expose] public section

set_option warn.sorry false

namespace AlFranSimpsonTuffley

open Finset SimpleGraph

/-- Vertices of the `n`-dimensional hypercube `Q_n`, represented as subsets of `Fin n`. -/
abbrev Vertex (n : ℕ) := Finset (Fin n)

/-- Flip coordinate `d` of a hypercube vertex `v`. -/
def flip {n : ℕ} (v : Vertex n) (d : Fin n) : Vertex n := symmDiff v {d}

/-- The `n`-dimensional hypercube graph `Q_n` on `Vertex n`. -/
def hypercube (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := ∃ d : Fin n, flip u d = v
  symm := ⟨fun u _ ⟨d, h⟩ =>
    ⟨d, Eq.trans (congrArg (fun w => flip w d) h.symm) (symmDiff_symmDiff_cancel_right ({d} : Vertex n) u)⟩⟩
  loopless := ⟨fun v ⟨d, h⟩ =>
    if hd : d ∈ v then
      (Finset.mem_symmDiff.mp (Eq.mp (congrArg (d ∈ ·) h.symm) hd)).elim
        (fun h1 => h1.2 (Finset.mem_singleton_self d))
        (fun h2 => h2.2 hd)
    else
      hd (Eq.mp (congrArg (d ∈ ·) h)
        (Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_singleton_self d, hd⟩)))⟩

/-- A spanning tree of the `n`-dimensional hypercube `Q_n`. -/
abbrev SpanningTree (n : ℕ) := { G : SimpleGraph (Vertex n) // G ≤ hypercube n ∧ G.IsTree }

/-- Number of edges of a subgraph `G ≤ Q_n` in coordinate direction `d`. -/
noncomputable def dirCount {n : ℕ} (G : SimpleGraph (Vertex n)) (d : Fin n) : ℕ :=
  Nat.card { u : Vertex n // d ∉ u ∧ G.Adj u (flip u d) }

/-- The directional edge-count signature of a spanning tree of `Q_n`. -/
noncomputable def signature {n : ℕ} (T : SpanningTree n) : Fin n → ℕ :=
  dirCount T.1

/-- Single edge slide between two spanning trees of `Q_n`: replace an edge `{u, flip u d}`
of `T₁` by the opposite edge `{flip u s, flip (flip u d) s}` across a 2-face in direction `s ≠ d`. -/
def EdgeSlide {n : ℕ} (T₁ T₂ : SpanningTree n) : Prop :=
  ∃ (u : Vertex n) (d s : Fin n), d ≠ s ∧
    s(u, flip u d) ∈ T₁.1.edgeSet ∧
    T₂.1.edgeSet = insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)})

/-- Reachability in the edge-slide graph. -/
abbrev SlideReachable {n : ℕ} : SpanningTree n → SpanningTree n → Prop :=
  Relation.ReflTransGen EdgeSlide

/-- Connectivity of the edge-slide graph `E(S)` for a signature `S`. -/
def EdgeSlideGraphConnected {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∀ T₁ T₂ : SpanningTree n, signature T₁ = S → signature T₂ = S → SlideReachable T₁ T₂

/-- `S` is a signature of `Q_n` if some spanning tree of `Q_n` has signature `S`. -/
def IsSignature {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∃ T : SpanningTree n, signature T = S

/-- `S` is reducible if some proper nonempty subset `A` of directions has sum `2^|A| - 1`. -/
def IsReducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1

/-- `S` is irreducible if it is a signature and not reducible. -/
def IsIrreducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  IsSignature S ∧ ¬ IsReducible S

/-- `S` reduces to an irreducible signature by repeatedly deleting saturated coordinates
of count `2^(k-1)` in dimension `k ≥ 2`. -/
inductive IsUnsatIrreducible : ∀ {n : ℕ}, (Fin n → ℕ) → Prop
  | base {n : ℕ} {S : Fin n → ℕ} : IsIrreducible S → IsUnsatIrreducible S
  | sat {n : ℕ} {S : Fin (n + 1) → ℕ} (k : Fin (n + 1)) :
      1 ≤ n → S k = 2 ^ n →
      IsUnsatIrreducible (S ∘ k.succAbove) → IsUnsatIrreducible S

/-- `S` is quasi-irreducible if it is a reducible signature whose unsaturated part is irreducible. -/
def IsQuasiIrreducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  IsSignature S ∧ IsReducible S ∧ IsUnsatIrreducible S

end AlFranSimpsonTuffley

open AlFranSimpsonTuffley

/-- Al Fran, Simpson & Tuffley (2019), Conjecture 8.1 (Main Theorem): for every `n ≥ 1` and every
spanning-tree signature `S : Fin n → ℕ` of `Q_n`, the edge-slide graph `E(S)` is connected if and
only if `S` is irreducible or quasi-irreducible. -/
theorem conjecture_8_1 {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsIrreducible S ∨ IsQuasiIrreducible S := by
  sorry

/-- Conjecture 8.1 (`IsUnsatIrreducible` form): for every `n ≥ 1` and every spanning-tree signature
`S : Fin n → ℕ` of `Q_n`, `E(S)` is connected if and only if `S` reduces to an irreducible
signature by iterated deletion of saturated coordinates. -/
theorem conjecture_8_1_iff_unsatIrreducible {n : ℕ} (hn : 1 ≤ n)
    (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsUnsatIrreducible S := by
  sorry

/-- Main sufficiency theorem for irreducible signatures: for every `n ≥ 1` and every irreducible
signature `S : Fin n → ℕ`, the edge-slide graph `E(S)` is connected. -/
theorem edgeSlideGraphConnected_of_irreducible :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {S : Fin n → ℕ}, IsIrreducible S → EdgeSlideGraphConnected S := by
  sorry

/-- Concrete non-vacuity witnesses in dimensions `n = 2, 3, 4, 5` covering quasi-irreducible,
irreducible, and disconnected strictly reducible signatures. -/
theorem conjecture_8_1_concrete_witnesses :
    (IsQuasiIrreducible (![1, 2] : Fin 2 → ℕ) ∧ EdgeSlideGraphConnected (![1, 2] : Fin 2 → ℕ)) ∧
    (IsIrreducible (![2, 2, 3] : Fin 3 → ℕ) ∧ EdgeSlideGraphConnected (![2, 2, 3] : Fin 3 → ℕ)) ∧
    (IsQuasiIrreducible (![1, 2, 4] : Fin 3 → ℕ) ∧ EdgeSlideGraphConnected (![1, 2, 4] : Fin 3 → ℕ)) ∧
    (IsIrreducible (![3, 4, 4, 4] : Fin 4 → ℕ) ∧ EdgeSlideGraphConnected (![3, 4, 4, 4] : Fin 4 → ℕ)) ∧
    (IsSignature (![1, 3, 5, 6] : Fin 4 → ℕ) ∧ ¬ EdgeSlideGraphConnected (![1, 3, 5, 6] : Fin 4 → ℕ)) ∧
    (IsIrreducible (![2, 5, 8, 8, 8] : Fin 5 → ℕ) ∧ EdgeSlideGraphConnected (![2, 5, 8, 8, 8] : Fin 5 → ℕ)) ∧
    (IsSignature (![1, 3, 5, 11, 11] : Fin 5 → ℕ) ∧ ¬ EdgeSlideGraphConnected (![1, 3, 5, 11, 11] : Fin 5 → ℕ)) := by
  sorry
