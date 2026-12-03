# The modified ordered Bell transform equals $(B_n-(-1)^n)/2$

## Source and exact scope

[OEIS A089677](https://oeis.org/A089677), entered in 2004, is the exponential convolution of the ordered Bell numbers with alternating signs, after setting their zeroth term to zero. Write $S(n,i)$ for Stirling numbers of the second kind and $B_n=\sum_{i=0}^n i!\,S(n,i)$ for the ordinary ordered Bell numbers, including $B_0=1$. Put $B'_0=0$ and $B'_n=B_n$ for $n>0$. The checked identity concerns this convolution and uses exact rational division.

**Theorem.** For every integer $n\ge0$,
$$
\sum_{k=0}^n\binom nk B'_k(-1)^{n-k}
=\frac{B_n-(-1)^n}{2}.
$$

## Proof

For a sequence $f$ define $T_s f(n)=\sum_{k=0}^n\binom nk f(k)s^{n-k}$ over $\mathbb Q$. This operator is linear. Let $Ef(k)=f(k+1)$. Pascal's identity, grouping the contribution with lower index $k$ and that with lower index $k+1$, gives
$$
T_s f(n+1)=T_s(Ef+sf)(n).
$$
It follows that $T_sT_t=T_{s+t}$. For a proof by induction on $n$, at zero both sides evaluate to $f(0)$. For the successor, the shift formula gives $E(T_t f)=T_t(Ef+tf)$, so $T_sT_t f(n+1)=T_sT_t(Ef+(s+t)f)(n)$. Apply the induction hypothesis to the new input and then the shift formula with parameter $s+t$. Also $T_0 f=f$, since only the summand $k=n$ survives, using $0^0=1$.

Write $s_i(n)=S(n,i)$ and let $\delta(n)$ be one at zero and zero otherwise. The Stirling recurrence is $s_{i+1}(n+1)=s_i(n)+(i+1)s_{i+1}(n)$ and $s_0=\delta$. We first show $T_1s_i(n)=s_{i+1}(n+1)$ for every $n,i$. At $n=0$, both sides are one for $i=0$ and zero otherwise. If the identity holds at $n$ and $i=0$, then $Es_0=0$, so $T_1s_0(n+1)=T_1s_0(n)=s_1(n+1)=s_1(n+2)$. For index $i+1$, the shift formula and recurrence give
$$
\begin{aligned}
T_1s_{i+1}(n+1)
 &=T_1\bigl(s_i+(i+2)s_{i+1}\bigr)(n)\\
 &=s_{i+1}(n+1)+(i+2)s_{i+2}(n+1)=s_{i+2}(n+2).
\end{aligned}
$$
This completes the induction.

For every $k\le n$, the sum defining $B_k$ can be extended through $i=n$ since $S(k,i)=0$ for $i>k$. By interchanging the finite sums and using the identity just proved,
$$
T_1B(n)=\sum_{i=0}^n i!\,S(n+1,i+1)
       =\sum_{i=0}^n\bigl(i!\,S(n,i)+(i+1)!\,S(n,i+1)\bigr).
$$
The first sum is $B_n$ and the second is $B_n-\delta(n)$: the term for $i+1=n+1$ vanishes and the omitted term for index zero is $\delta(n)$. So $T_1B+\delta=2B$. Applying $T_{-1}$ gives $B_n+(-1)^n=2T_{-1}B(n)$, since $T_{-1}\delta(n)=(-1)^n$ by its single nonzero term. Now $B'=B-\delta$, so subtracting $T_{-1}\delta$ gives the stated result, including $n=0$.

## Lean statements

OMA.S_oeis_a089677.claim states the identity for the modified convolution with rational division. OMA.solution proves it. The auxiliary lemmas prove composition of the transforms, their action on Stirling numbers, and the relation $T_1B+\delta=2B$. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v1.90.0/results/a089677-ordered-bell-identity/Claim.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v1.90.0/results/a089677-ordered-bell-identity/Proof.lean)
