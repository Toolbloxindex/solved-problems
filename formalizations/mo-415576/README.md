# Smooth fibers in Stein factorization: formal statement

[Source problem](https://mathoverflow.net/questions/415576) (2022)

Let $X$ and $Y$ be complex projective varieties with $X$ smooth, and let $f : X \to Y$ be projective and surjective with connected fibers. Given its Stein factorization $f = g \circ \tilde f$, the problem asks, “If all scheme-theoretic fibers of $f$ are smooth and irreducible (not necessarily of the same dimension), is $g$ an isomorphism?

## What the formal statement says

Let $f:X\to Y$ be a projective surjection of integral complex projective schemes with $X$ smooth over $\mathbb C$, and suppose that over every scheme point $y\in Y$ the scheme-theoretic fiber is connected, irreducible, and smooth over the residue field at $y$. In every Stein factorization $f=g\circ h$ through a scheme $Z$, with $g$ finite and $\mathcal O_Z\to h_*\mathcal O_X$ an isomorphism, $g:Z\to Y$ is an isomorphism.

## Scope notes

Complex projective varieties are integral projective schemes over $\operatorname{Spec}\mathbb C$, with the complex field lifted to the universe of the schemes. Projectivity is expressed by a closed immersion into projective space over the target, constructed by base change from Proj of the polynomial ring in $n+1$ degree-one variables for $n : \mathbb N$. Morphisms of complex schemes commute with the structure maps. A Stein factorization is specified by the composition equation, finiteness of $g$, and the isomorphism from the structure sheaf of $\tilde Y$ to the direct image along $\tilde f$, expressed on every open. Fibers use all scheme points $y$ and fiber over the residue field at $y$. Connectedness and irreducibility refer to the topology of that fiber. Smoothness is relative to the residue field for the fibers and to the complex base for $X$. The conclusion is a scheme isomorphism.

The following material from the source is outside the formal statement. The background assertion that $g$ is bijective and the comments about a cuspidal curve, reduced fibers, and differentials.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/183797)

## Verification

Accepted by the official LeftToSolve checker at pin `f0abc0bc9d3521c4da73461468700c87d498b791`. The [Lean statement](statement.lean) has SHA-256 `0da2084f70e691c0e0f4fa046e5659e96b819a3aa61e35a0add60fce5d3f7823`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-415576)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
