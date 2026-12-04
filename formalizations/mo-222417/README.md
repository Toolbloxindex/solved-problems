# Connectivity of the group of invertible elements of C(S²) ⊗ A: formal statement

[Source problem](https://mathoverflow.net/questions/222417) (2015)

For every complex C*-algebra with a group of invertible elements, the group of invertible elements of $C(S^{2}) \otimes A$ is connected if and only if the group of invertible elements of $A$ is connected. The problem asks: Is it true to say that $A$ satisfy the above property if and only if the group of invertible elements of $A$ is connected?

## What the formal statement says

For every unital complex $C^*$-algebra $A$, its group of invertible elements is norm-connected exactly when the invertible elements of the algebra of continuous maps from the unit sphere $S^2$ to $A$ form a connected space in the uniform norm. This function algebra realizes the completed $C^*$-tensor product $C(S^2)\otimes A$. The formalization covers the proposed equivalence for unital algebras, with the broader classification left open.

## Scope notes

c star algebra supplies the complex unital C*-algebra structure, as required by the group of invertible elements of $A$. The sphere is the radius-one metric sphere centered at zero in three-dimensional real Euclidean space, with the subspace topology. $C(S^{2})$ means complex-valued continuous functions. The completed C*-tensor product uses the unique C*-tensor norm for this pair, since $C(S^{2})$ is nuclear, and is modeled by the canonical continuous-function algebra continuous map into $A$. Its compact-open topology agrees with the uniform norm topology on this compact domain. In each algebra connected is applied to the subset of elements satisfying unit, with the inherited norm topology.

The following material from the source is outside the formal statement. the broader request to classify the algebras with the spherical connectivity property, the finite-dimensional observation, and the comments about unitaries, K-theory, path-connectedness, homotopy groups and stabilization.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-222417) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/182916)

## Verification

Accepted by the official LeftToSolve checker at pin `8699fca3a44b806f34ad3771a9e2b902d24edf06`. The [Lean statement](statement.lean) has SHA-256 `29098e9233ac07c39294f61a26a38db5442c82b0cf3813538ba575575e937466`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-222417)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
