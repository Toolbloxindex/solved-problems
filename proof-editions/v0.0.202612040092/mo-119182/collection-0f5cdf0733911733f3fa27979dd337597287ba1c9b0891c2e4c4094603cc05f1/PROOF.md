# Exact formula for $M(n-1)$ under the coupled recurrences and initial equations for $M,N\colon\mathbb N\to\mathbb R$ and $n\in\mathbb N$, $n\ge 2$

## Source and exact scope

In the 2013 MathOverflow problem “Asymptotics of system of linear equations,” majid asks how to estimate the terminal value $M(n-1)$ for large $n$ and how to prove the observed order of growth $\Theta(n^{3/2})$. [MathOverflow problem](https://mathoverflow.net/questions/119182)

The formal claim is the statement from LeftToSolve's open-math-agents repository (commit 8040456fa62b99bb60d777c6925b36e82dbb4036). The statement uses sequences on all natural-number indices and imposes equations only on the source's ranges for $M$ and $N$.

For each natural number at least two, every pair of real sequences that meets the two initial equations and both recurrences on the stated ranges has the same terminal $M$ value. Two coefficient sequences computed from the parameter alone give that value. This conditional formula is a supporting result for the large-$n$ question. The theorem assumes a solution, and the proposed $\Theta(n^{3/2})$ estimate is outside its scope.

**Theorem.** Fix a natural number $n\ge 2$. For all natural-number indices $p$, define the real coefficients $a_p$ and $b_p$ by

$$
a_0=1,\qquad b_0=\frac{2}{n},\qquad
a_{p+1}=1+\frac{p+1}{n}a_p,\qquad
b_{p+1}=\frac{2}{n}a_{p+1}+\frac{p+1}{n}b_p.
$$

Let $M,N\colon\mathbb N\to\mathbb R$ satisfy the initial equations

$$
N(0)=1+\frac{n-1}{n}M(n-1),\qquad
M(1)=1+\frac{n-2}{n}M(n-1)+\frac{2}{n}N(0).
$$

Suppose also that for every natural number $p$ with $1\le p\le n-2$,

$$
N(p)=1+\frac{n-p-1}{n}M(n-1)+\frac{p}{n}N(p-1),
$$

and for every natural number $p$ with $2\le p\le n-1$,

$$
M(p)=1+\frac{n-p-1}{n}M(n-1)+\frac{2}{n}N(p-1)+\frac{p-1}{n}M(p-1).
$$

Then

$$
M(n-1)=n\left(1+\frac{a_{n-2}}{b_{n-2}}\right).
$$

When $n=2$, both recurrence ranges are empty and both initial equations still apply.

## Proof

Since $n\ge 2$, the real denominator $n$ is positive. Both coefficient sequences are strictly positive. At index zero, $a_0=1$ and $b_0=2/n$ are positive. If $a_p,b_p>0$, then $a_{p+1}$ is $1$ plus a nonnegative product, so it is positive. In the equation for $b_{p+1}$, the first term is positive because $2/n>0$ and $a_{p+1}>0$, and the second term is nonnegative. This proves positivity by induction.

Put $x=M(n-1)$ and $d=1-x/n$. We prove simultaneously, for $0\le p\le n-2$, that

$$
N(p)=x+a_p d,\qquad M(p+1)=x+a_p+b_p d.
$$

The initial equation for $N(0)$ gives $N(0)=x+d$. Substituting into the initial equation for $M(1)$ gives

$$
M(1)=1+\frac{n-2}{n}x+\frac{2}{n}(x+d)=x+1+\frac{2}{n}d.
$$

These are the two formulas at $p=0$.

For the induction step, assume both formulas at $p$ and suppose $p+1\le n-2$. Then $1\le p+1\le n-2$, so the recurrence for $N$ applies at $p+1$. Substituting the induction formula for $N(p)$ gives

$$
\begin{aligned}
N(p+1)
&=1+\frac{n-p-2}{n}x+\frac{p+1}{n}(x+a_p d)\\
&=x+\left(1+\frac{p+1}{n}a_p\right)d
=x+a_{p+1}d.
\end{aligned}
$$

Also $2\le p+2\le n-1$, so the recurrence for $M$ applies at $p+2$. Substituting the new formula for $N(p+1)$ and the induction formula for $M(p+1)$ gives

$$
\begin{aligned}
M(p+2)
&=1+\frac{n-p-3}{n}x+\frac{2}{n}(x+a_{p+1}d)
  +\frac{p+1}{n}(x+a_p+b_p d)\\
&=x+\left(1+\frac{p+1}{n}a_p\right)
  +\left(\frac{2}{n}a_{p+1}+\frac{p+1}{n}b_p\right)d\\
&=x+a_{p+1}+b_{p+1}d.
\end{aligned}
$$

This completes the simultaneous induction.

At $p=n-2$, the second formula has left side $M(n-1)=x$. Subtracting $x$ and multiplying by $n$ yields

$$
0=n a_{n-2}+n b_{n-2}-b_{n-2}x.
$$

Since $b_{n-2}>0$, dividing by $b_{n-2}$ gives the stated value of $x$.

## Lean statements

- `OMA.S_mo_119182.a` and `OMA.S_mo_119182.b` define the two coefficient sequences with a real parameter in place of $n$.
- `OMA.S_mo_119182.main` states the exact terminal-value formula for every natural number $n\ge 2$ and every pair of real-valued sequences satisfying the four recurrence hypotheses. [Lean statement](statement.lean)
- `OMA.mo119182_coeff_pos` proves that both coefficients are positive at every natural-number index for a positive real parameter.
- `OMA.solution` proves the type of `OMA.S_mo_119182.main` by simultaneous induction and the terminal equation. [Lean proof](proof.lean)
