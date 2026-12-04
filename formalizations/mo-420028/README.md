# Tiling space with supertile of hypercube unfoldings: formal statement

[Source problem](https://mathoverflow.net/questions/420028) (2022)

The problem asks for a single supertile assembled from all congruence classes of hypercube nets. Can the $261$ unfoldings of the hypercube be face-to-face glued together, each used exactly once, to form a supertile that can then tile $3$-space monohedrally?

## What the formal statement says

There exists an assembly of 261 unfoldings of the unit 4-cube, one for each Euclidean congruence class of unfolding solids, allowing reflections. Each unfolding places the eight cubical facets with disjoint interiors and connects them along original square hinges matched pointwise, while the assembly also has disjoint cube interiors across unfoldings and connects the unfoldings through shared full square faces. Isometric copies of the union cover $\mathbb R^3$ with pairwise disjoint interiors.

## Scope notes

The hypercube is the real unit $4$-cube. Its eight cubical facets are indexed by an axis in the 4 indices starting at zero and a side in Bool, with false for 0 and true for 1. Each facet is identified with the unit cube in real Euclidean $3$-space by deleting its fixed coordinate. An unfolding places those cubes by isometries with pairwise disjoint interiors. The placements agree pointwise on the retained square hinges and the hinges connect all eight cubes. Connectivity is expressed by reflexive transitive closure. The the 261 indices starting at zero indices enumerate the resulting unions up to Euclidean congruence, allowing reflections. The assembled copies have disjoint cube interiors, and full common unit-square faces connect the copies. The supertile is their union. A monohedral tiling is a set of Euclidean-isometric copies covering the whole space with pairwise disjoint interiors. Its copies may have arbitrary orientations and positions.

The following material from the source is outside the formal statement. The count of planar cube nets, the plane tilings by individual cube nets, the four planar supertiles and their tilings, the space tilings by individual hypercube nets, and the comment about the Conway criterion and a possible three-dimensional analogue.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030019/mo-420028) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189516)

## Verification

Accepted by the official LeftToSolve checker at pin `a830c04d51f9877317943359f9046016ce59f353`. The [Lean statement](statement.lean) has SHA-256 `b095bde85d2f9f612fa8cebea5f42e12696a2a1e162f20eb876d812c1a21c98e`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-420028)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
