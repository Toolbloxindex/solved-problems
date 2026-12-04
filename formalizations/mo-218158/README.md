# Root polylogarithm dominance problems: formal statement

[Source problem](https://mathoverflow.net/questions/218158) (2015)

I am trying to prove that if $c_2\approx 1.03$ is the unique solution to $f_1(e^{\frac{2\pi i}{3}};s) = f_3(1;s)$ then for $s>c_2,$ and $r\in (0,1),$ $$ f_1(re^{\frac{2\pi i }{3}};s)>f_3(re^{\frac{2\pi i }{3}};s) $$.

## What the formal statement says

Let $\zeta=e^{2\pi i/3}$ and, for $k=1,3$, set $f_k(z;s)=k^{-1}\operatorname{Re}(\operatorname{Li}_{s+1}(z^k)^{1/(s+1)})$, using the principal complex power and the polylogarithm series $\operatorname{Li}_p(w)=\sum_{j=1}^\infty w^j/j^p$. If $c_2$ is the unique positive real solution of $f_1(\zeta;c_2)=f_3(1;c_2)$, then $f_1(r\zeta;s)>f_3(r\zeta;s)$ for every real $s>c_2$ and every real $0<r<1$.

## Scope notes

The threshold, order parameter, and radius are real, and the polylogarithm argument is complex. The series uses tsum over natural indices n, with source index n + 1 and denominator given by rpow. The threshold equation is considered for positive s, the domain where the defining series at 1 converges. The threshold is specified by that equation and uniqueness on this domain. The quoted decimal describes its approximate location. The index k is natural and takes values 1 and 3 here. The radical is the principal cpow with real exponent 1 / (s + 1) cast to ℂ, followed by re and scaling by 1 / k. The ray is given by exp at 2πi/3 and the radius ranges over ioo 0 1.

The following material from the source is outside the formal statement. The motivating description of zero attractors during the deformation between partition and plane partition polynomials.

## Status

Proved by us · [Proof page](https://www.tomdco.com/research/v0.0.202612030007/mo-218158) · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/189516)

## Verification

Accepted by the official LeftToSolve checker at pin `6bcf4fdb690757a11ee6581156a77aa6d0e87aa6`. The [Lean statement](statement.lean) has SHA-256 `437b2f5636fc9c99cc74c308005a30776e7c19aef4a8a5ff08a570bb81ca3710`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-218158)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
