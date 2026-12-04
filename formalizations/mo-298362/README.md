# Finding a cyclic cubic extension of a field: formal statement

[Source problem](https://mathoverflow.net/questions/298362) (2018)

Let $E/K$ be a Galois extension of degree $6$ with Galois group $S_3$, and choose distinct transpositions $s_1,s_2$. Suppose $s_1(x)=s_2(x)=x^{-1}$ and $x$ is not of the form $y(s_1s_2)(y)(s_1s_2)^2(y)$ for any $y\in E$.

## What the formal statement says

Let $E/K$ be a Galois extension of degree six with its Galois group identified with $S_3$, choose distinct transpositions $s_1,s_2$, and write $\sigma=s_1s_2$. Suppose $x\in E^\times$ satisfies $s_1(x)=s_2(x)=x^{-1}$ and $z\sigma(z)\sigma^2(z)\ne x$ for every $z\in E$. There is a degree-three extension $L/E$, Galois over $K$ with group isomorphic to $\mathbb Z/3\mathbb Z\times S_3$, and a group-homomorphic section of restriction to $E$ whose lift $\tilde\sigma$ of $\sigma$ satisfies $y\tilde\sigma(y)\tilde\sigma^2(y)=x$ for some $y\in L$, with $x$ viewed in $L$.

## Scope notes

Fields and their inclusions use Field, Algebra, and scalar tower. Degrees are natural-valued finite module dimension and Galois extensions use galois. The chosen identification of the group of $K$-algebra automorphisms of $E$ with permutations (the 3 indices starting at zero) specifies the transpositions via swap. Automorphism products act by composition. The group $\mathbf{Z}/3\mathbf{Z}$ is the additive group of the integers modulo 3 written multiplicatively. The splitting is a group homomorphism right inverse to restrict normal hom. In $L$, the norm expression uses the image of $x$ under algebra map E L and the lifted automorphisms. The non-norm hypothesis excludes $x=0$ by taking $y=0$. The witness field $L$ is taken in the universe of $E$, which suffices for any finite extension of $E$ by transporting its structure along a finite basis.

The following material from the source is outside the formal statement. The parenthetical descriptions via the quadratic subextension, the background on cyclicity of degree $3$ division algebras, and the proposed cube-root approach.

## Status

LeftToSolve PR · [Proof page](https://www.tomdco.com/research/v0.0.202612030008/mo-298362) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/188820)

## Verification

Accepted by the official LeftToSolve checker at pin `5cad840067e9a05b5bdbd759dd938bba536be4d5`. The [Lean statement](statement.lean) has SHA-256 `56fe8aaecae40f9a8c4084fe79e33e02b773e9d5581ed235b6e40b267bf0b50c`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-298362)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
