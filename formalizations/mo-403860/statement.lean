import Mathlib

/-!
# Adding one to the number of perfect matchings

Source: https://mathoverflow.net/questions/403860 (Turbo, 2021-09-13; CC BY-SA).
Credit: @Toolbloxindex

“Is there a graph construction from $G_1$ to get a bipartite graph with perfect matching count $P_1+1$ in polynomial time without knowing $P_1$?” Here $P_1$ is the perfect matching count of the input bipartite graph $G_1$.

Publication title: Sum of number of perfect matchings and a constant constuction

Formal reading: There exists one function from finite bipartite graphs to finite bipartite graphs
that a deterministic Turing machine computes using only the input graph's encoding, in time polynomial
in its length. For every input graph, the output has exactly one more perfect matching.

Conventions: Graphs are finite, undirected, and simple, with vertices labelled from $0$ to $n-1$
for a natural number $n$. The empty graph is allowed. Mathlib's bipartiteness predicate applies to
the underlying simple graph. The machine reads and writes a bit list consisting of $n$ ones,
a zero delimiter, and the upper-triangular adjacency bits in lexicographic order of vertex pairs
$i<j$. Mathlib's polynomial-time TM2 notion measures time in steps as a polynomial in the input bit length.
A perfect matching is a spanning matching subgraph, and its count is the natural cardinality of
the type of these subgraphs, with the empty matching counted on zero vertices.

Not stated here: The introductory identity multiplying the two perfect matching counts under disjoint union.
-/

namespace OMA.S_mo_403860

/-- A finite labelled simple graph specified by one bit for each unordered pair of vertices. -/
structure LabelledGraph where
  vertexCount : ℕ
  upperAdjacency : (i j : Fin vertexCount) → i < j → Bool

/-- The simple graph obtained by symmetrizing the upper-triangular adjacency data. -/
def LabelledGraph.toSimpleGraph (G : LabelledGraph) : SimpleGraph (Fin G.vertexCount) :=
  SimpleGraph.fromRel fun i j =>
    (if h : i < j then G.upperAdjacency i j h else false) = true

/-- The unary vertex count, a zero delimiter, and the adjacency bits in lexicographic order. -/
def LabelledGraph.encode (G : LabelledGraph) : List Bool :=
  List.replicate G.vertexCount true ++ [false] ++
    (List.finRange G.vertexCount).flatMap fun i =>
      (List.finRange G.vertexCount).flatMap fun j =>
        if h : i < j then [G.upperAdjacency i j h] else []

/-- A finite labelled simple graph whose underlying graph is bipartite. -/
def BipartiteGraph := {G : LabelledGraph // G.toSimpleGraph.IsBipartite}

/-- The number of spanning matching subgraphs of the underlying simple graph. -/
noncomputable def LabelledGraph.perfectMatchingCount (G : LabelledGraph) : ℕ :=
  Nat.card {M : G.toSimpleGraph.Subgraph // M.IsPerfectMatching}

theorem main :
    ∃ construct : BipartiteGraph → BipartiteGraph,
      Nonempty
        (Turing.TM2ComputableInPolyTime
          (fun G : BipartiteGraph => G.val.encode)
          (fun G : BipartiteGraph => G.val.encode) construct) ∧
      ∀ G : BipartiteGraph,
        (construct G).val.perfectMatchingCount = G.val.perfectMatchingCount + 1 := by
  sorry

end OMA.S_mo_403860
