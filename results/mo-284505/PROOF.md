# The Dirac measure at zero gives mass one to $[0,1]$ and zero to $(0,1)$

## Source and exact scope

The problem asks when a distribution on the real line can be integrated against the indicator of an interval. It asks specifically about Dirac at zero over $[0,1]$ and $(0,1)$, and also discusses $H^{-1}$ and Gaussian white noise. The source catalogue credits Hausdorff for the problem. [MathOverflow problem 284505](https://mathoverflow.net/questions/284505)

The upstream repository records the statement at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` with the attribution “statement submitted by @Genbox”.

The theorem settles the Dirac endpoint example, a special case of the problem, by interpreting Dirac at zero as a Borel measure on the real line. Its claim is limited to this fixed atom and the two specified intervals, with no additional hypotheses. The closed interval contains the atom and receives its entire mass. The open interval omits the atom and has zero mass. Integrating each real-valued interval indicator against the measure gives the corresponding mass as a real number.

**Theorem.** Let $\delta_0$ be the Dirac measure at $0$ on $\mathbb R$. For a set $A\subseteq\mathbb R$, let $\mathbf 1_A$ denote the real-valued indicator that equals $1$ on $A$ and $0$ elsewhere. Then all four equalities hold:

$$
\begin{aligned}
\delta_0([0,1]) &= 1, & \delta_0((0,1)) &= 0, \\
\int_{\mathbb R}\mathbf 1_{[0,1]}(x)\,d\delta_0(x) &= 1, &
\int_{\mathbb R}\mathbf 1_{(0,1)}(x)\,d\delta_0(x) &= 0.
\end{aligned}
$$

The first two equalities are in the extended nonnegative reals. The last two are real-valued Lebesgue integrals.

## Proof

Since $0\leq 0$ and $0\leq 1$, we have $0\in[0,1]$. Membership in $(0,1)$ would require $0<0$, which is impossible by irreflexivity of the strict order. Hence $0\notin(0,1)$.

Both intervals are Borel sets, since one is closed and the other is open. The Dirac measure formula gives $\delta_0(A)=1$ if $0\in A$ and $\delta_0(A)=0$ if $0\notin A$. Applying the formula to the two membership facts gives the two mass equalities.

Each indicator is measurable because its interval is Borel. It is also integrable against $\delta_0$, since it is bounded by $1$ in absolute value and $\delta_0$ has total mass $1$. The Dirac integration formula evaluates the integral of each indicator at the atom, so $\int_{\mathbb R}\mathbf 1_A(x)\,d\delta_0(x)=\mathbf 1_A(0)$ for each of the two intervals. Evaluating the indicators with the same membership facts gives $1$ for the closed interval and $0$ for the open interval, proving the remaining equalities.

## Lean statements

- `OMA.S_mo_284505.main` states the conjunction of the two Dirac mass equalities and the two real-valued indicator integral equalities. [Lean statement](statement.lean)
- `OMA.solution` proves that conjunction. It establishes both endpoint membership facts and applies Mathlib’s `Measure.dirac_apply` for the masses and `integral_dirac` for the integrals. The lemmas `indicator_of_mem` and `indicator_of_notMem` evaluate the corresponding indicators. [Lean proof](proof.lean)
