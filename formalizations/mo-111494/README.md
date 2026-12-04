# Non-zero, divergence-free vector fields on 2-torus: formal statement

[Source problem](https://mathoverflow.net/questions/111494) (2012)

Let $X$ be a nowhere vanishing vector field preserving the standard area $\mu=d\theta\wedge d\zeta$ on the two-torus. Write $i_X\mu=dh+ad\theta+bd\zeta$ for a smooth function $h$ and real constants $a,b$.

## What the formal statement says

Let $X$ be a smooth, nowhere-vanishing, divergence-free vector field on the unit-period two-torus with standard area form $\mu=d\theta\wedge d\zeta$. For any real $a,b$ such that $\iota_X\mu=dh+a\,d\theta+b\,d\zeta$ for a smooth torus function $h$, there are a smooth torus diffeomorphism $\phi$ and a smooth nowhere-zero real function $r$ on the torus with $\phi^*X=r(b\,\partial_\theta-a\,\partial_\zeta)$.

## Scope notes

Both angles have period one, so the torus is the product of two real unit add circles. Functions on it and vector fields in its global coordinate frame are represented by periodic lifts on $\mathbb R\times\mathbb R$. Smoothness is continuous differentiability ℝ ∞, coordinate derivatives are fderiv, and area preservation means the coordinate divergence vanishes. The real constants $a,b$ are the coefficients of the given decomposition, which is an equality on every tangent vector for some periodic $h$. A torus diffeomorphism is represented by a Diffeomorph of the plane whose forward and inverse maps descend through the quotient. Pullback is pullback on these lifts. Re-scaling means multiplication by a smooth, nowhere-zero real function on the torus, with either sign allowed.

The following material from the source is outside the formal statement. The progress discussion's observation about $a,b$ being not both zero, its sufficient conditions and proposed map for the $b=0$ case, its strong isotopy assertion, and the answer's assertions about measured foliations.

## Status

Open

## Verification

Accepted by the official LeftToSolve checker at pin `55302ff7aa8f54439c7ca23b0b90eb46b75a05e9`. The [Lean statement](statement.lean) has SHA-256 `3c25b6bd1851d633238b3621c481e98470e87e462f7609ba64464f8819056d91`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-111494)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
