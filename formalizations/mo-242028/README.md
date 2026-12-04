# Weak convergence in H₀¹ and strong convergence in L²: formal statement

[Source problem](https://mathoverflow.net/questions/242028) (2016)

For an open set with the stated boundary regularity and the two closures of the compactly supported smooth divergence-free fields, the problem asks whether weak convergence has a strongly convergent subsequence with the same limit. Is the following statement true?

## What the formal statement says

For every open $\Omega\subseteq\mathbb R^n$, bounded or unbounded, whose boundary can be locally flattened by $C^k$ diffeomorphisms for some integer $k\ge2$, let $V$ and $H$ be the closures of the compactly supported smooth divergence-free vector fields in $H_0^1(\Omega)$ and $L^2(\Omega)$, respectively. If a sequence in $V$ converges weakly to $u\in V$, some subsequence converges in the $L^2$ norm of $H$ to the field component of $u$.

## Scope notes

The ambient space is Euclidean space ℝ (the n indices starting at zero) for finite natural dimension n. The open set can be unbounded. Its frontier is locally flattened to a hyperplane by mutually inverse C^k charts, for finite natural k ≥ 2. Test fields are represented by their smooth zero extensions, with compact topological support contained in the open set. Divergence is the trace of the Fréchet derivative. Both Lp factors use exponent two and Lebesgue volume restricted to the open set, so their representatives are identified almost everywhere. The closure of the test-field graphs realises V in the product of H and the derivative Lp space. The product norm and the derivative operator norm induce the same topology as the full Sobolev norm in finite ambient dimension. Weak convergence is tested by all continuous real linear functionals on V. Sequence indices are natural numbers, and a subsequence uses a strictly increasing index map. The projection to H retains the field component, with strong convergence in its inherited L² norm.

The following material from the source is outside the formal statement. The observations about weak convergence implying boundedness, compactness of the inclusion on bounded domains, and the argument conditional on compactness.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030002/mo-242028) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174617)

## Verification

Accepted by the official LeftToSolve checker at pin `776c5a677b6a8731b895e01b9d0d3fb2aa55d901`. The [Lean statement](statement.lean) has SHA-256 `30bd0bef8f53c8e808609de626b02c09cd67fafddf403d193fd5e36972a9ceb7`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-242028)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
