# Equivalent condition for compact group to act transitively: formal statement

[Source problem](https://mathoverflow.net/questions/410058) (2021)

Let a Lie group $ G $ act transitively on a connected compact manifold $ M $, and suppose the commutator subgroup of $ \pi_1(M) $ is finite. Then can we conclude that there exists some compact group $ K $ (probably related to the maximal compact subgroup of $ G $) which acts transitively on $ M $?

## What the formal statement says

Let $M$ be a connected compact Hausdorff second-countable manifold without boundary on which a finite-dimensional real Lie group acts jointly continuously and transitively. For any base point $x\in M$, finiteness of the commutator subgroup of $\pi_1(M,x)$ suffices for the existence of a compact Hausdorff topological group with a jointly continuous transitive action on $M$.

## Scope notes

The manifold is a Hausdorff, second-countable topological manifold without boundary, given by a a system of compatible local charts over Euclidean space ℝ (the m indices starting at zero). The Lie group is a Hausdorff, second-countable real smooth manifold with smooth group operations, using lie group at regularity ∞. Both dimensions range over ℕ, including zero. The fundamental group is fundamental group M x at an arbitrary basepoint x of the connected manifold. The commutator subgroup is commutator, with finiteness of its carrier expressed by Finite. Actions are left mul actions, jointly continuous by a continuous scalar action and transitive by pretransitive. The witness is a compact Hausdorff topological group, using compactness, T2Space, and topological group. Its carrier can live in the universe of M by taking the image of the action in the homeomorphism group of M.

The following material from the source is outside the formal statement. the opening implication from a compact transitive action to a finite commutator subgroup, the cited result under the stronger assumption that the whole fundamental group is finite, or any particular relationship between K and a maximal compact subgroup of G.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-410058) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `1d1683621ddbd817641585836c166d5f9557562f`. The [Lean statement](statement.lean) has SHA-256 `72c6347616ecc5a8fb7e7332a1f3a33774dc8430e7489e180049021c407f70cd`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-410058)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
