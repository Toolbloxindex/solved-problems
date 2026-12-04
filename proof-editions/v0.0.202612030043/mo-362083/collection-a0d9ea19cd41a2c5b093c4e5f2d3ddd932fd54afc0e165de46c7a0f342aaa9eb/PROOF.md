# A scalar counterexample to the no-jump identity implied by the proposed Radon–Nikodym formula

## Source and exact scope

The source problem asks whether a proposed formula gives the Radon–Nikodym derivative of the first pure-jump Markov law $\mu_1$ with respect to the second law $\mu_2$ on the path history $F_t$ through time $t$. The first jump kernel is $h(x,dy)$ and the second is $e^{-g(x,y)}h(x,dy)$, where $g$ is bounded and continuous. The proposed exponent subtracts the sum of $g$ over the jumps and the time integral of the difference between the second and first total jump rates. The source writes $c$ in its finiteness condition without defining it. We read that condition as referring to $h$, the kernel used in the generators. The catalogue credits Ivan Petrov for the [MathOverflow problem](https://mathoverflow.net/questions/362083).

The Lean declaration is the statement submitted by @Genbox in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. This supporting result is a calculation with fixed real constants. For the rate-two and rate-one example at time one, the logarithmic tilt halves the rate. The proposed weight on a path with no jumps is $e$, so weighting the second process's no-jump probability gives one, which differs from the first process's no-jump probability. The Poisson process argument below supplies the connection to the path-space formula.

**Counterexample.** For the real exponential $\exp$ and natural logarithm $\log$, the following two identities and inequality hold.

$$
\begin{aligned}
\exp(-\log 2) &= \tfrac12, \\
\exp\bigl(-2(\exp(-\log 2)-1)\bigr) &= \exp(1), \\
\exp(-1)\,\exp\bigl(-2(\exp(-\log 2)-1)\bigr) &\ne \exp(-2).
\end{aligned}
$$

## Proof

Since $2>0$, the exponential and natural logarithm satisfy $\exp(\log 2)=2$. The identity $\exp(-u)=1/\exp(u)$ at $u=\log 2$ gives $\exp(-\log 2)=1/2$. Substituting this equality in the second exponent gives $-2(1/2-1)=1$.

By the exponential addition law, the product in the third relation is $\exp(-1)\exp(1)=\exp(-1+1)$. Since $-2<-1+1$, strict monotonicity gives $\exp(-2)<\exp(-1+1)$, proving the claimed inequality. The Lean proof uses `norm_num` to establish the three closed real arithmetic propositions $0<2$, $-2(1/2-1)=1$, and $-2<-1+1$.

### Connection to the source problem

Take both processes on $\mathbb R$, started at $0$, with each jump increasing the state by $1$. Set $h(x,dy)=2\delta_{x+1}(dy)$, where $\delta_{x+1}$ is the unit point mass at $x+1$, and set $g(x,y)=\log 2$ for all $x,y$. This constant $g$ is bounded and continuous. The first identity gives $e^{-g(x,y)}h(x,dy)=\delta_{x+1}(dy)$, so the two kernels have finite total masses $2$ and $1$ at every state.

Realize the processes as Poisson counting processes of rates $2$ and $1$. At rate $r$, an interval of length $s$ has one jump with probability $rs+o(s)$ and at least two with probability $o(s)$ as $s$ tends to zero. Independent increments give the Markov property. For bounded $f$, the zero-jump contribution to the expected change is zero and the contribution from two or more jumps is $o(s)$. Dividing the contribution from one jump by $s$ and taking the limit gives the generator $r(f(x+1)-f(x))$ at state $x$, as specified by the two kernels.

The two laws on $F_1$ are mutually absolutely continuous. For each positive jump count $k$, the joint density of the ordered jump times together with the event of exactly $k$ jumps by time $1$ is $r^k e^{-r}$ on $0<t_1<\cdots<t_k<1$, by multiplying the exponential waiting-time densities and the probability of no further jump by time $1$. This density is positive on the same region for both rates. The single path with zero jumps also has positive probability for both rates. The count and the ordered times determine the path through time $1$.

Let $A$ be the event of no jumps through time $1$. It belongs to $F_1$ and has probabilities $\mu_1(A)=\exp(-2)$ and $\mu_2(A)=\exp(-1)$, since the probability of zero events by time $1$ at Poisson rate $r$ is $\exp(-r)$. On $A$, the jump sum is empty and the difference of the total rates in the time integral is the constant $2(\exp(-\log 2)-1)$. The proposed factor on $A$ is therefore $\exp(-2(\exp(-\log 2)-1))$. If the proposed factor were the derivative on $F_1$, its integral over $A$ against $\mu_2$ would equal $\mu_1(A)$. The third relation is precisely the failure of that equality.

## Lean statements

- `OMA.S_mo_362083.main` states the conjunction of the rate multiplier identity, the proposed factor identity, and the inequality for the weighted no-jump probability. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction by evaluating the multiplier and the factor, then using strict monotonicity of the exponential. [Lean proof](proof.lean)
