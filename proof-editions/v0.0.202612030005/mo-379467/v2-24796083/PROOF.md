# No counterexample to smooth realization from all-orders Peano realization

## Source and exact scope

Jannik Pitt asked for a Hausdorff locally convex real topological vector space in which every sequence has an all-orders Peano realization but some sequence has no smooth realization. The checked result refutes that existence claim. Smoothness means that all successive derivatives exist and are continuous as maps on $\mathbb R$, with each derivative taken by the difference quotient in the topology of the space. [MathOverflow 379467 (2020)](https://mathoverflow.net/questions/379467).

**Theorem.** In a Hausdorff locally convex real topological vector space $V$, assume that for every sequence $(v_j)_{j\ge0}$ in $V$ there is $g:\mathbb R\to V$ satisfying, for all $N\ge0$,
$$
g(t)-\sum_{j=0}^N \frac{t^j}{j!}v_j=o(|t|^N)\qquad(t\to0,\ t\ne0).
$$
Then every such sequence is realized by a smooth $f:\mathbb R\to V$ with $f^{(j)}(0)=v_j$ for all $j$, including $f(0)=v_0$. Here the little-$o$ means convergence to zero in $V$ after division by $|t|^N$.

## Proof

### Cutoff interpolation

Fix a sequence and its Peano realization $g$. Take the smooth cutoff $c(u)=\theta((4-u^2)/3)$, where $\theta$ is the smooth transition equal to zero on $(-\infty,0]$ and one on $[1,\infty)$. Thus $c=1$ on $[-1,1]$ and $c=0$ outside $(-2,2)$. Put $h_m=2^m$ and choose distinct interpolation nodes $u_i=1+1/(i+1)$ for $i\ge0$. If $L_{n,i}$ is the Lagrange basis polynomial of node $i$ for the first $n+1$ nodes, put
$$
W_{n,i}(u)=(c(u)-c(2u))L_{n,i}(u).
$$
All derivatives of these weights vanish when $|u|<1/2$ or $|u|>2$. For each $n$, there is a bound $B(n)$ for $\sum_{i=0}^n|W_{n,i}^{(j)}(u)|$ for all $j\le n$ and $u\in[-2,2]$, by continuity and compactness. Take $n_m$ to be the greatest $n\le m$ with $B(n)\le h_m$, defaulting to zero if there is none. For every fixed $N$, eventually $n_m\ge N$ and $B(n_m)\le h_m$, since eventually $m\ge N$ and $h_m\ge B(N)$.

For $x\ne0$ define
$$
D_j(x)=\sum_{m\ge0}\sum_{i=0}^{n_m}
h_m^j W_{n_m,i}^{(j)}(h_m x)\, g(u_i/h_m),
\qquad D_j(0)=v_j .
$$
On any small neighborhood bounded away from zero, all sufficiently large $m$ have $h_m|x|>2$. These sums are therefore locally finite away from zero. Termwise differentiation there gives $D_j'=D_{j+1}$ and gives continuity of each $D_j$.

### Polynomial reproduction and the remainder

Let $P_N(t)=\sum_{l=0}^N(t^l/l!)v_l$. In the order-zero sum, replacing $g$ by $P_N$ makes the inner sum equal to $(c(h_m x)-c(h_{m+1}x))P_N(x)$ whenever $n_m\ge N$. This follows by applying Lagrange interpolation to each monomial of degree at most $N$ and then multiplying by its vector coefficient. In a sufficiently small punctured neighborhood of zero all other scales have $h_m|x|<1/2$, so both their weights and their cutoff differences vanish. The cutoff differences telescope to $c(x)=1$, since $c(h_m x)$ eventually vanishes. The order-zero sum with samples of $P_N$ thus equals $P_N(x)$ throughout that punctured neighborhood. Differentiating within it shows that the corresponding order-$j$ sum equals $P_N^{(j)}(x)$.

Fix $j$ and one of the continuous seminorms $p$ defining the locally convex topology. Use $N=j+4$. The Peano limit gives $\delta>0$ such that $p(g(t)-P_N(t))\le t^{j+4}$ for $0<t<\delta$. For $x\ne0$ sufficiently small, a contributing scale has $n_m\ge j$, $B(n_m)\le h_m$, and $1/2\le h_m|x|\le2$. Each sample $u_i/h_m$ then lies in $(0,4|x|]$, so it is below $\delta$. The seminorm of the order-$j$ contribution of the sample errors is bounded by
$$
h_m^j B(n_m)(2/h_m)^{j+4}
\le 2^{j+4}h_m^{-3}
\le 2^{j+6}|x|^2h_m^{-1}.
$$
By the triangle inequality and $\sum_{m\ge0}2^{-m}=2$, this yields $p(D_j(x)-P_N^{(j)}(x))\le2^{j+7}|x|^2$. The numerical powers and geometric-sum bound are checked by Lean as part of the estimate.

As this holds near zero for each defining seminorm, $x^{-1}(D_j(x)-P_N^{(j)}(x))\to0$ in $V$. In particular $D_j(x)\to P_N^{(j)}(0)=v_j$. The difference quotient at zero for $D_j$ is the sum of this vanishing term and the difference quotient for $P_N^{(j)}$, which tends to $v_{j+1}$. Hence each $D_j$ is continuous at zero and has derivative $D_{j+1}$ there as well as elsewhere. Taking $f=D_0$ realizes the prescribed smooth derivatives. This works for every sequence by the assumed Peano property and rules out the proposed space.

## Lean statements

`OMA.S_mo_379467.HasPeanoJet` and `OMA.S_mo_379467.IsSuccessiveDerivativeFamily` define the two realization properties. `OMA.S_mo_379467.main` asks for a space separating them, and `OMA.disproof` proves its negation. `Mo379467.raw_taylor` gives local polynomial reproduction, `Mo379467.raw_estimate` bounds the remainder, and `Mo379467.jet_realizes` constructs the derivative family. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-379467/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-379467/proof.lean).
