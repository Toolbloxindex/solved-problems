# Interpolating between curves in different characteristics: formal statement

[Source problem](https://mathoverflow.net/questions/363904) (2020)

For any two distinct primes and any positive integer genus, choose smooth proper geometrically connected curves of that genus over the respective prime fields. Is there a proper flat morphism $X\to\mathrm{Spec}\:\mathbb{Z}$ such that the fibers over $p$ and $q$ are isomorphic to the chosen curves?

## What the formal statement says

For any distinct primes $p,q$, any positive integer $g$, and any smooth proper geometrically connected curves $C_p$ over $\mathbb F_p$ and $C_q$ over $\mathbb F_q$ both of genus $g$, there exists a proper flat scheme over $\operatorname{Spec}\mathbb Z$ whose fibers at $p$ and $q$ are isomorphic to $C_p$ and $C_q$ over their respective prime fields. Here the curves have topological Krull dimension one, and genus $g$ is expressed by the first structure-sheaf cohomology having cardinality $p^g$ and $q^g$, respectively.

## Scope notes

Primes are natural numbers and the genus parameter is a positive integer. Schemes are taken in universe zero, and the prime field of order p is the integers modulo p. A curve has topological Krull dimension one. Smoothness, properness, geometric connectedness, and flatness use the corresponding morphism properties. Genus is the dimension over the prime field of the first Zariski cohomology of the structure sheaf, expressed by the cardinality p raised to the given genus. The fibers are scheme pullbacks along the maps induced by integer reduction, and their isomorphisms are in the corresponding categories of schemes over the prime fields.

The following material from the source is outside the formal statement. The comments on weak approximation and the elliptic-curve example.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174424)

## Verification

Accepted by the official LeftToSolve checker at pin `d7fbdf5d99af2f5ed8205fea0f02f212de90edaf`. The [Lean statement](statement.lean) has SHA-256 `5cd3d7bbf15d34f436a7c6d49784c2cb23c0aa46158261d0655a2b6d79468cc2`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-363904)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
