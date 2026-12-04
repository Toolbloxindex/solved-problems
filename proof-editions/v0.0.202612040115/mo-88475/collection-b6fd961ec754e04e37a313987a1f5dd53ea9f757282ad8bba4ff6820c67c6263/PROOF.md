# A continuous path $x\colon\mathbb R\to\mathbb R^2$ from the origin attains its maximum distance on $[0,T]$ for $T\geq 0$, determining upper bounds and first hits of positive radii

## Source and exact scope

In the MathOverflow problem, chris in physics asks how the expected minimum radius of a disk centered at the origin that contains a planar Brownian path up to a fixed time relates to the expected first time the path hits a circle of fixed radius. The problem also asks what to call the expected enclosing radius as a function of time. [MathOverflow problem](https://mathoverflow.net/questions/88475)

Statement from LeftToSolve's open-math-agents repository (commit 1b9d17c179439077ebd6848a0896cf16fd374415).

Take a continuous planar path defined for all real times and starting at the origin. On the closed interval from time zero to any nonnegative time horizon, some point of the path lies as far from the origin as any other point in that interval. A proposed real distance bound holds throughout the interval exactly when it is at least this farthest distance. A circle centered at the origin with positive radius is first hit during the interval exactly when its radius is at most the farthest distance. The distance at the first hit equals the radius, and the path is strictly closer to the origin at every earlier nonnegative time. This is a pathwise supporting result for the problem about Brownian expectations and terminology.

**Theorem.** Let $x\colon\mathbb R\to\mathbb R^2$ be continuous with $x(0)=0$, and let $T\in\mathbb R$ satisfy $T\geq 0$. Using the Euclidean norm, there exists $M\in\mathbb R$ with the following properties.

1. There is a time $t\in[0,T]$ with $\|x(t)\|=M$.
2. For every $r\in\mathbb R$, the inequality $\|x(t)\|\leq r$ holds for every $t\in[0,T]$ if and only if $M\leq r$.
3. For every real $R>0$, we have $R\leq M$ if and only if there is a first-hit time $\tau\in[0,T]$ with $\|x(\tau)\|=R$ and $\|x(s)\|<R$ for every $s\in[0,\tau)$.

## Proof

Put $f(t)=\|x(t)\|$. Continuity of the Euclidean norm and of $x$ gives continuity of $f$, and $x(0)=0$ gives $f(0)=0$. The interval $I=[0,T]$ is compact and contains $0$ because $T\geq 0$. By the extreme value theorem, $f$ attains a maximum at some $m\in I$. Take $M=f(m)$. If $f(t)\leq r$ for every $t\in I$, evaluation at $m$ gives $M\leq r$. Conversely, if $M\leq r$, maximality gives $f(t)\leq M\leq r$ for every $t\in I$.

Fix $R>0$ and suppose $R\leq M$. Consider the set of times

$$
S=I\cap f^{-1}([R,\infty)).
$$

The ray $[R,\infty)$ is closed, so its preimage under $f$ is closed. Thus $S$ is a closed subset of the compact interval $I$. It is nonempty because it contains $m$. Applying the extreme value theorem to the identity function on $S$ gives a least element $\tau$ of $S$. For any $s$ with $0\leq s<\tau$, we have $s\in I$ since $\tau\leq T$. If $f(s)\geq R$, then $s\in S$, contradicting the minimality of $\tau$. Hence $f(s)<R$ at every such $s$.

By definition of $S$, $f(\tau)\geq R$. Since $0\leq\tau$ and $f(0)=0<R$, the intermediate value theorem on $[0,\tau]$ gives a time $u\in[0,\tau]$ with $f(u)=R$. The inclusion $[0,\tau]\subseteq I$ gives $u\in S$. Thus $\tau\leq u$ by minimality, and $u\leq\tau$ gives $u=\tau$. Therefore $f(\tau)=R$, with every earlier nonnegative time strictly below the threshold as required.

Conversely, if a time $\tau\in I$ satisfies the stated first-hit conditions, then $R=f(\tau)\leq M$ by maximality. This proves the equivalence for every positive $R$.

## Lean statements

- `OMA.S_mo_88475.main` states the existence of an attained maximum for a continuous planar path from the origin on $[0,T]$ with $T\geq 0$, together with the upper-bound and positive-radius first-hit equivalences. [Lean statement](statement.lean)
- `OMA.solution` proves that statement. It uses `IsCompact.exists_isMaxOn` to attain the maximum, `IsCompact.exists_isMinOn` to minimize the identity on the compact set of threshold times, and `intermediate_value_Icc` to show that the least threshold time hits the radius exactly. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/88475>) — chris in physics  
Formal statement — from LeftToSolve's open-math-agents repository (commit 1b9d17c179439077ebd6848a0896cf16fd374415)
