# Strengthening of Suslin's rigidity argument?: formal statement

[Source problem](https://mathoverflow.net/questions/175931) (2014)

Let $k$ be algebraically closed, $C$ a smooth projective curve over $k$, $i$ a K-theory degree, and $\ell$ a prime different from the characteristic of $k$. For any class of $K_i(k(C),\mathbb{Z}/\ell)$ in the image of $K_i(C,\mathbb{Z}/\ell)$, Wendt asks, “Is it true that the class becomes constant in $K_i(L,\mathbb{Z}/\ell)$, where $L$ is the maximal unramified extension of $k(C)$?” Constant means in the image of the scalar extension from $K_i(k,\mathbb{Z}/\ell)$.

## What the formal statement says

Let $C$ be a smooth projective integral curve over an algebraically closed field $k$, and let $L$ be the compositum, inside an algebraic closure of $k(C)$, of the function-field extensions arising from integral finite étale covers of $C$. For every degree $i\ge 0$ and every prime $\ell\ne\operatorname{char}(k)$, a class in $K_i(k(C);\mathbb Z/\ell)$ that comes from $K_i(C;\mathbb Z/\ell)$ restricts to a class in $K_i(L;\mathbb Z/\ell)$ obtained by scalar extension from $K_i(k;\mathbb Z/\ell)$.

## Scope notes

The base is an algebraically closed field. The curve is an integral scheme of Krull dimension one with a smooth morphism to Spec k that factors as a closed immersion into a finite-dimensional projective space over k followed by its structure morphism. Projective space uses Proj with the total-degree grading on the multivariate polynomial ring in n+1 variables. The function field is the stalk at the generic point. The maximal unramified extension is the compositum, inside algebraic closure of the function field, of the subextensions arising from integral finite étale covers of the whole curve. Degrees and coefficient primes are natural numbers, with degree zero included and characteristic zero represented by the characteristic of the ring k = 0. The connective algebraic K-theory of a scheme uses the exact category of finite locally free sheaves of modules with short exact sequences of sheaves. The second delooping is the geometric realization of the diagonal of the three simplicial directions in the nerve of isomorphisms of the double Waldhausen S-construction. Finite-coefficient classes in degree i are homotopy classes of maps from the Moore space with cells in dimensions i+1 and i+2 and attaching degree ℓ into that simply connected delooping. Pullback on classes is induced by pullback of sheaves of modules, applied to each exact diagram. The map from the constants uses the composite to Spec k.

The following material from the source is outside the formal statement. Suslin's rigidity over the algebraic closure, the separate requests for examples or explanations, the Coombes computations and conjecture, the suggestions involving Jacobians and motives, the étale comparison problem, and the comments on other settings and Brauer classes.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174205)

## Verification

Accepted by the official LeftToSolve checker at pin `32743308fc735b76dbe42626e7a5b86f2741cdb1`. The [Lean statement](statement.lean) has SHA-256 `5866e055886d7da429cd2a7bc3133b8651b13e036dae99e43ee11a8ec38ccd34`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-175931)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
