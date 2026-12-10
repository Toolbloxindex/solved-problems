# Statement Check: Al Fran, Simpson & Tuffley (2019), Conjecture 8.1

Reference: H. A. Al Fran, D. J. W. Simpson, and C. P. Tuffley, "Characterisation and classification of signatures of spanning trees of the n-cube", *Australas. J. Combin.* 75(3) (2019), 259-295 (`arXiv:1807.11183v2`), Conjecture 8.1.

## Verbatim Lean 4 Definitions (`AlFranSimpsonTuffley/Basic.lean`)

```lean
abbrev Vertex (n : ℕ) := Finset (Fin n)
def flip {n : ℕ} (v : Vertex n) (d : Fin n) : Vertex n := symmDiff v {d}
def hypercube (n : ℕ) : SimpleGraph (Vertex n) where
  Adj u v := ∃ d : Fin n, flip u d = v
  symm := ⟨fun _ _ ⟨d, h⟩ => ⟨d, by rw [← h, flip_flip]⟩⟩
  loopless := ⟨fun v ⟨d, h⟩ => flip_ne v d h⟩

abbrev SpanningTree (n : ℕ) := { G : SimpleGraph (Vertex n) // G ≤ hypercube n ∧ G.IsTree }
noncomputable def dirCount {n : ℕ} (G : SimpleGraph (Vertex n)) (d : Fin n) : ℕ :=
  Nat.card { u : Vertex n // d ∉ u ∧ G.Adj u (flip u d) }
noncomputable def signature {n : ℕ} (T : SpanningTree n) : Fin n → ℕ := dirCount T.1

def EdgeSlide {n : ℕ} (T₁ T₂ : SpanningTree n) : Prop :=
  ∃ (u : Vertex n) (d s : Fin n), d ≠ s ∧
    s(u, flip u d) ∈ T₁.1.edgeSet ∧
    T₂.1.edgeSet = insert s(flip u s, flip (flip u d) s) (T₁.1.edgeSet \ {s(u, flip u d)})
abbrev SlideReachable {n : ℕ} : SpanningTree n → SpanningTree n → Prop :=
  Relation.ReflTransGen EdgeSlide
def EdgeSlideGraphConnected {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∀ T₁ T₂ : SpanningTree n, signature T₁ = S → signature T₂ = S → SlideReachable T₁ T₂

def IsSignature {n : ℕ} (S : Fin n → ℕ) : Prop := ∃ T : SpanningTree n, signature T = S
def IsReducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ ∑ d ∈ A, S d = 2 ^ A.card - 1
def IsIrreducible {n : ℕ} (S : Fin n → ℕ) : Prop := IsSignature S ∧ ¬ IsReducible S
inductive IsUnsatIrreducible : ∀ {n : ℕ}, (Fin n → ℕ) → Prop
  | base {n : ℕ} {S : Fin n → ℕ} : IsIrreducible S → IsUnsatIrreducible S
  | sat {n : ℕ} {S : Fin (n + 1) → ℕ} (k : Fin (n + 1)) :
      1 ≤ n → S k = 2 ^ n → IsUnsatIrreducible (S ∘ k.succAbove) → IsUnsatIrreducible S
def IsQuasiIrreducible {n : ℕ} (S : Fin n → ℕ) : Prop :=
  IsSignature S ∧ IsReducible S ∧ IsUnsatIrreducible S
```

## Verbatim Main Theorem (`AlFranSimpsonTuffley/MainTheorem.lean`)

```lean
theorem conjecture_8_1 {n : ℕ} (hn : 1 ≤ n) (S : Fin n → ℕ) (hS : IsSignature S) :
    EdgeSlideGraphConnected S ↔ IsIrreducible S ∨ IsQuasiIrreducible S
```

## Exact Mapping to AST19 (2019)

| AST19 Concept | Lean 4 Identifier | Notes |
| --- | --- | --- |
| Hypercube `Q_n` and spanning trees | `hypercube n`, `SpanningTree n` | Vertices as `Finset (Fin n)` (`{0,1}^n`) |
| Directional signature `S` | `signature T`, `IsSignature S` | `isSignature_iff` proves Tuffley (2012) inequalities |
| Edge slide and graph `E(S)` | `EdgeSlide`, `EdgeSlideGraphConnected S` | Single 2-face slide across `s ≠ d`; `ReflTransGen` |
| Reducible / irreducible / quasi-irreducible | `IsReducible`, `IsIrreducible`, `IsQuasiIrreducible` | Iterated deletion of saturated coords `2^(k-1)` (`k ≥ 2`) |
| Conjecture 8.1 (both directions, all `n ≥ 1`) | `conjecture_8_1` | Standard axioms only; non-vacuity verified for `n = 2..5` |
