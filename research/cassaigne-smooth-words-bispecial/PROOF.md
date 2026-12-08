## Complementary siblings

The finite derivative takes run lengths and discards a singleton boundary run at either end. A finite word is smooth if iterating this derivative reaches the empty word with all run lengths at most two. A smooth word is strong bispecial if each of its four two-sided extensions is smooth.

Start from the empty word. At each step, the two children of $u=u_1\cdots u_m$ have run lengths $1,u_1,\ldots,u_m,1$ and start with different letters. They are complementary words. The derivative and first letter distinguish all the words at each height $h$, so the level $T_h$ has $2^h$ words. Together these levels give all the strong bispecial words. The counting formula and the tree are due to Cassaigne and Henry. [Definition 3.1 through Proposition 3.12](https://arxiv.org/pdf/2603.10733v6#page=12)

For $x(u)=|u|+4$ and $\delta(u)=|u|_2-|u|/2$, a child's shifted length is $(3/2)x(u)+\delta(u)$. Complementary siblings share a shifted length $x$ and have opposite discrepancies $\pm\delta$. With $r=3/2$ and $d=|\delta|/(rx)$ the mean reciprocal square among their four children is

$$
\frac{(rx+\delta)^{-2}+(rx-\delta)^{-2}}{2}
=\frac{1}{r^2x^2}\frac{1+d^2}{(1-d^2)^2}.
$$

Thus with $A_h=2^{-h}\sum_{u\in T_h}x(u)^{-2}$ and $d_h=\max_{u\in T_h}|\delta(u)|/(rx(u))$, the estimate is $A_{h+1}\le r^{-2}D(d_h)A_h$ for $h\ge1$, where $D(d)=(1+d^2)/(1-d^2)^2$ increases on $[0,1)$.

## Counting short words

The counting formula is $p(n)=1+n+\sum_h\sum_{u\in T_h}(n+3-x(u))_+$, where $y_+=\max(y,0)$. If $A_h\le C\mu^{-2h}$ with $\mu>\sqrt2$, set $N=n+3$ and $H=\lfloor\log N/\log\mu\rfloor$. Through height $H$, the total contribution is at most $N2^{H+1}$. Above height $H$, at most $N^2 2^h A_h$ words have shifted length below $N$ at height $h$. Each contributes at most $N$. The resulting geometric tail is at most $CN^3(2/\mu^2)^{H+1}/(1-2/\mu^2)$. Since $N<\mu^{H+1}$, the whole sum is $O(N2^H)$, which gives the upper exponent $1+\log2/\log\mu$.

Cassaigne and Henry's frequency bound, applied also to the complement, gives $|\delta(u)|\le |u|/12500$ for all sufficiently long finite smooth words. Thus $d_h\le1/18750$ at sufficiently large heights. The moment estimate gives $A_h\le C\lambda^{-2h}$ for $\lambda=(3/2)(1-18750^{-2})/\sqrt{1+18750^{-2}}$, and $\lambda>1.49992>\sqrt2$. The paper gives the rational bounds that put the exponent less than $2\cdot10^{-8}$ above $\rho$. [Proposition 5.1 and §5.1](https://arxiv.org/pdf/2603.10733v6#page=21)

For the conditional result, the absence of three consecutive ones gives $|u|-|u|_2\le 2(|u|_2+1)$ and hence shifted lengths grow by at least $4/3$ at every step. The assumed uniform logarithmic frequency rate gives $d_h=O(h^{-1/2-\eta})$. Since $\log D(d)\le 4d^2$ for $0\le d\le1/3$, the factors $D(d_h)$ have a bounded product. The upper exponent with $\mu=r$ is then $\rho$. The published lower bound gives the corresponding order $\Theta(n^\rho)$. [Cassaigne and Henry, Theorem 1.31](https://arxiv.org/pdf/2603.10733v6#page=15)

The PDF gives both full proofs. The finite Python replay checks the moment identity, the counting identity and rational enclosures for the competing exponents.
