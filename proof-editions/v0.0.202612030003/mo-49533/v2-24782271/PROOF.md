# A trivial fibration whose ordinary mapping-cylinder projection fails homotopy lifting

## Source and exact scope

The [2010 MathOverflow problem](https://mathoverflow.net/questions/49533) asks whether the projection from the ordinary mapping cylinder of a fibration to its base is again a fibration. Here fibration means a continuous map with the homotopy lifting property for all topological spaces. The cylinder of $p:E\to B$ is the quotient of $(E\times[0,1])\sqcup B$ that identifies $(e,1)$ with $p(e)$ in the base summand. The checked result concerns arbitrary topological spaces and this quotient topology.

**Counterexample.** With the product topology on $B=\mathbb R^{\mathbb N\times\mathbb R}$ and the discrete topology on $\mathbb N$, the projection $p:\mathbb N\times B\to B$ is a Hurewicz fibration, but the canonical map $q:M_p\to B$ from its ordinary mapping cylinder is not.

## Proof

For $p$, any initial lift specifies a continuous $\mathbb N$-coordinate, which can be held fixed while its $B$-coordinate follows the given homotopy. This yields a continuous lift. Write $v(b)$ for the point of the base in $M_p$ over $b$ and $c(n,b,s)$ for the image of $((n,b),s)$. Thus $c(n,b,1)=v(b)$ and $q(c(n,b,s))=b$. The map $q$ is continuous by the quotient topology. The subset $U_n$ consisting of points $c(n,b,s)$ with $s<1$ is open: its preimage is the open $n$th branch below height $1$ in the cylinder summand and empty in the base summand.

Take the test space $M_p\times B$. Use the initial lift $(c,y)\mapsto c$ and the homotopy $H((c,y),t)=q(c)+ty$, continuous in each product coordinate. Suppose a continuous lift $L$ exists. Write $s_m=1-1/(m+1)$ for $m\in\mathbb N$. For each $n,m$, continuity at $((c(n,0,s_m),0),0)$ ensures that $L(((c(n,0,s_m),y),t))$ belongs to $U_n$ for $y$ in a neighborhood of $0$ and $t$ in a neighborhood of zero in $[0,1]$. A neighborhood in $B$ contains every function vanishing on some finite set of coordinates. Choose such a set $K_{n,m}$ and choose a time $0<t_{n,m}\le1/(m+1)$ in the time neighborhood. Then any $y$ vanishing on $K_{n,m}$ gives a lifted point in $U_n$ at that time.

For each $n$, there is $k_n\in\mathbb R$ such that $(n,k_n)$ is outside every $K_{n,m}$, because a countable union of finite sets is countable. Let $y_{n,m}$ be supported at that single coordinate, with value $m/t_{n,m}$. At $((c(n,0,s_m),y_{n,m}),t_{n,m})$ the lift lies on branch $n$, at some height $a_{n,m}<1$. Its base coordinate $b$ satisfies $b(n,k_n)=m$ because the lift projects to $H$.

Let $F$ consist of all points $c(n,b,a_{n,m})$ with $b(n,k_n)=m$. It is closed in $M_p$. Its preimage in the base summand is empty. In the cylinder summand its preimage is a union of closed sets given by fixing the discrete branch coordinate $n$, the real coordinate $b(n,k_n)=m$ and the height $a_{n,m}$. On each branch the family over $m$ is locally finite, since a coordinate neighborhood bounded above meets only finitely many of the nonnegative integer values $m$. Branches are open and closed, so the entire preimage is closed. This proves closedness by the quotient topology.

The lift at $((v(0),0),0)$ is $v(0)$ and is outside $F$. By continuity there are product neighborhoods $U$ of $v(0)$, $V$ of $0$ in $B$, and $D$ of zero in $[0,1]$ whose product is sent outside $F$. Choose a finite coordinate test set $J$ such that every element of $B$ vanishing on $J$ belongs to $V$. Choose $n$ greater than every first coordinate in $J$. Then all $y_{n,m}$ lie in $V$. As $m\to\infty$ the points $c(n,0,s_m)$ tend to $v(0)$ by continuity of the cylinder parametrization, and $t_{n,m}$ tend to zero by their upper bound. For sufficiently large $m$ the corresponding input lies in $U\times V\times D$, but its lift is in $F$ by construction. This contradiction proves failure of the homotopy lifting property.

## Lean statements

OMA.S_mo_49533.main states preservation of the Hurewicz lifting property under the ordinary mapping-cylinder projection. OMA.disproof proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-49533/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/mo-49533/proof.lean)
