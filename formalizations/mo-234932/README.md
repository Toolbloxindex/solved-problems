# Specific type operators and basic sequences: formal statement

[Source problem](https://mathoverflow.net/questions/234932) (2016)

Let one linear operator act continuously on the space $s$ of rapidly decreasing sequences, its dual $s'$, and $\ell_2$, with a continuous inverse on $\ell_2$. For the standard unit vectors $e_j$, the author asks, “Can we deduce $(Te_j)_j\subset s$ is a basic sequence in $s$?

## What the formal statement says

Over the real or complex scalars, let $s$ be the rapidly decreasing sequence space with its weighted supremum topology and $s'$ its strong dual, realized as the polynomial-growth sequences. If a continuous linear operator $T$ on $s'$ restricts along the coordinate inclusions to a continuous linear map on $s$ and a continuous linear automorphism of $\ell_2$ with continuous inverse, then the images of the standard unit vectors form a Schauder basis of their closed linear span in $s$. Every element of that span has a unique expansion whose initial partial sums converge in the topology of $s$.

## Scope notes

The scalar field is real or complex, using RCLike. Lean indices j n : ℕ represent source coordinate $j+1$ and exponent $n+1$. The degree-zero bound is redundant for both sequence spaces. Weighted boundedness uses $\ell^\infty$ submodule. The positive weights give a nested family of submodules whose union consists of the sequences of polynomial growth. The topology of $s$ comes from the weighted supremum norms. The strong dual topology on $s'$ is induced by the bilinear series pairing via uniform on fun on von Neumann bounded subsets of $s$. lp at exponent $2$ carries its norm topology. The continuous linear restrictions agree along the coordinate inclusions into $s'$, with a continuous linear equiv for the restriction to $\ell_2$. A basic sequence is a Schauder basis of its closed linear span in $s$. Its initial finite partial sums converge in the topology of $s$ using convergence along a filter.

The formal statement covers the source problem under these conventions.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030005/mo-234932) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/175680)

## Verification

Accepted by the official LeftToSolve checker at pin `3d770fe3067ff7ee43e56ecb7bb2838c0e102dc8`. The [Lean statement](statement.lean) has SHA-256 `5107e6f94b437e8839e2f9603ecdb5db8111cbbd9e9b694e44bb451b6f83e401`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-234932)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
