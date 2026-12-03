# A problem of braid words: formal statement

[Source problem](https://mathoverflow.net/questions/217529) (2015)

Let $\beta\in B(W,S)$. Assume that $\beta$ has two reduced braid words (i.e., words of minimal length with respect to the set $\bf{S}\cup\bf{S}^{-1}$) of the form $\sigma_{i_1}^{\varepsilon_1} \sigma_{i_2}^{\varepsilon_2}\cdots \sigma_{i_k}^{\varepsilon_k}$ and $\sigma_{i_1}^{\delta_1} \sigma_{i_2}^{\delta_2}\cdots \sigma_{i_k}^{\delta_k}$ respectively, where $i_j\in\{1,\dots,n\}$, $\varepsilon_{j},\delta_j\in\{\pm 1\}$.

## What the formal statement says

Let $\beta\in B(W,S)$. Assume that $\beta$ has two reduced braid words (i.e., words of minimal length with respect to the set $\bf{S}\cup\bf{S}^{-1}$) of the form $\sigma_{i_1}^{\varepsilon_1} \sigma_{i_2}^{\varepsilon_2}\cdots \sigma_{i_k}^{\varepsilon_k}$ and $\sigma_{i_1}^{\delta_1} \sigma_{i_2}^{\delta_2}\cdots \sigma_{i_k}^{\delta_k}$ respectively, where $i_j\in\{1,\dots,n\}$, $\varepsilon_{j},\delta_j\in\{\pm 1\}$. Then $\epsilon_j=\delta_j$ for all $j$.

## Scope notes

The finite Coxeter generating set is indexed by the n indices starting at zero for a natural number n, with formal index 0 corresponding to source index $1$. A coxeter matrix specifies the Coxeter system up to isomorphism. Its off-diagonal entry 0 denotes infinite Coxeter order and gives no relation. The Artin–Tits group is presented group with the alternating braid relations for finite off-diagonal orders. Signs are Booleans with true for $+1$ and false for $-1$. A word is a list of signed generators, multiplied in list order. It is reduced for a group element if it represents that element and has minimum length among all signed lists representing it. Word positions are indexed by the k indices starting at zero for a natural number k, with formal position 0 corresponding to source position $1$. The symbols $\epsilon_j$ and $\varepsilon_j$ refer to the same exponent.

The following material from the source is outside the formal statement. The reduction to comparing the first exponents and the special case where the projection to the Coxeter group remains reduced.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `48787d671245334ae39909bb348c9de7d0bd8058`. The [Lean statement](statement.lean) has SHA-256 `f2becc1b3597442f27cdbdcaa102a97c11d576efdc884a36635aee68e7602afa`.

[Formal statement page](https://www.tomdco.com/proofs/formalizations/mo-217529)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
