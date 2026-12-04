# Error bounds for π(x) − Li(x) and convergence of the associated Dirichlet integral: formal statement

[Source problem](https://mathoverflow.net/questions/341487) (2019)

For $I_s=\int_1^\infty (\pi(x)-Li(x))x^{-s-1}\,dx$, the problem asks: Does $I_s$ converge at $s=\Theta$, where $\Theta$ is the minimal real number such that $\pi(x)-Li(x) \ll x^{\Theta+ \epsilon}$ for any $\epsilon>0$ ?

## What the formal statement says

For $E(x)=\pi(x)-\operatorname{Li}(x)$, with primes counted up to and including $x$ and $\operatorname{Li}$ taken in the Cauchy principal-value sense, there is a least real $\theta$ such that $E(x)=O(x^{\theta+\varepsilon})$ as $x\to\infty$ for every real $\varepsilon>0$. At this exponent, $E(x)x^{-\theta-1}$ is integrable on each compact subinterval of $(1,\infty)$, and the improper integrals from $1$ to $2$ and from $2$ to $\infty$ both have finite limits.

## Scope notes

The integration variable, exponent, error, and limits are real. The prime count uses prime counting at the natural floor of $x$ and counts primes up to and including $x$. On $x>1$, $Li(x)$ uses the Cauchy principal value of the integral of $1/\log t$ from $0$ to $x$. It integrates $1/\log t - 1/(t-1)$ and adds $\log(x-1)$ using log. The regular part takes the value $1$ on $t\leq 0$ and $1/2$ at $t=1$. Both $Li$ and the Dirichlet integrand have value zero on $x\leq 1$ for totality. Powers are rpow. The bound is big-O at positive infinity for each positive real $\epsilon$, and least selects its least admissible exponent. The integral uses real interval integrals with Lebesgue measure. Convergence requires finite one-sided limits at $1$ and at positive infinity, using $2$ to split the integral and requiring integrability on compact subintervals of $(1,\infty)$.

The following material from the source is outside the formal statement. The comments' conditional assertions about convergence for particular locations of zeta zeros or particular values of $\Theta$.

## Status

LeftToSolve PR · [LeftToSolve PR](https://github.com/lefttosolve2/open-math-agents/pull/174955)

## Verification

Accepted by the official LeftToSolve checker at pin `e38b63bd5763876e0cf77cf6c4007c7055d6b241`. The [Lean statement](statement.lean) has SHA-256 `5357ac0b964aa2f6f97cc1fa3ebfff9e0e0c7efa6869dc30629a51c103ea66d0`.

[Formal statement page](https://www.tomdco.com/research/formalizations/mo-341487)

Formalized with AI assistance. Text licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean source is distributed with its [Apache 2.0 license](UPSTREAM-LICENSE.txt) and [upstream notices](UPSTREAM-NOTICE.txt).
