# A mapping-cylinder comparison that is not a Hurewicz fibration

The induced map of mapping cylinders of a pullback square of Hurewicz fibrations can fail to be a Hurewicz fibration in the category of topological spaces.

## Proof

Let $D=\mathbb N$ with its discrete topology and $F=\mathbb N^{\mathbb N}$ with the product topology. Use the pullback square of the map $D\to *$ and the projection $F\to *$. It has $D\times F$ in the upper left and projection $D\times F\to F$ along the top. Both vertical maps are product projections, so they are Hurewicz fibrations.

Write $C$ for the mapping cylinder of $D\to *$, with $(n,1)$ attached to the vertex $v$. The mapping cylinder $M$ of $D\times F\to F$ attaches $(n,a,1)$ to the point $a$ of $F$. Let $m:M\to C$ forget the $F$ coordinate. The coordinate itself descends to a continuous map $M\to F$.

There is a continuous family of paths in $C$ from $v$ to each $z\in C$. For $z=(n,t)$, traverse the $n$th branch at height $1-s(1-t)$ at time $s$. For $z=v$, use the constant path. On each branch the family is continuous into the compact-open path space and agrees with the constant path at height $1$. The quotient property and continuity of evaluation give continuity of the resulting homotopy.

If $m$ were a Hurewicz fibration, this homotopy, parametrized by $(a,z)\in F\times C$, would lift starting from the vertex $a$ of $M$. Along a lifted path, every coordinate of the map into $F$ is constant, since the time interval is connected and $\mathbb N$ is discrete. Accordingly, the lifted endpoint over $(a,(n,t))$ with $t<1$ must be $(n,a,t)$.

Define a continuous real function on $M$ by assigning $(n,a,t)$ the value $(1-t)a(n)$ and assigning points of $F$ the value zero. It is continuous on the domain of the mapping-cylinder quotient, since $D$ is discrete and evaluation at a fixed coordinate of $F$ is continuous. The assignments agree at the identified points. Composing with the supposed lifted endpoint thus gives a continuous real function $L$ on $F\times C$ and

$$
L(a,(n,t))=(1-t)a(n)\qquad(t<1).
$$

Continuity at the pair consisting of the zero sequence and $v$ would bound $L$ on a product neighborhood $U\times V$. But some coordinate $n$ is unrestricted on a basic neighborhood contained in $U$. In particular, $U$ contains the sequence vanishing except for an arbitrarily large value at $n$. As $V$ is a neighborhood of $v$, it contains a point on branch $n$ at some fixed $t<1$. Then $(1-t)a(n)$ is unbounded on $U\times V$. This contradiction proves the claim.

[Source problem on MathOverflow](https://mathoverflow.net/questions/39615)
