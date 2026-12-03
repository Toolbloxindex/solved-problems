# A counterexample to the Hurewicz fibration property for a mapping-cylinder comparison

## Source and exact scope

[Jeff Strom's MathOverflow problem (2010)](https://mathoverflow.net/questions/39615) asks whether a pullback square from a fibration $q:X\to A$ to a fibration $p:Y\to B$ induces a fibration of the mapping cylinders of the horizontal maps. The formal theorem is stated in ordinary topological spaces with ordinary products and quotient topologies. The cylinder of $f:X\to Y$ attaches $(x,1)$ in $X\times[0,1]$ to $f(x)\in Y$. A Hurewicz fibration has the homotopy lifting property for all test spaces. The compactly generated variant in the source discussion is outside this counterexample.

**Counterexample.** There is a pullback square of continuous maps with $q$ and $p$ Hurewicz fibrations for which the induced map $\operatorname{Cyl}(X\to Y)\to\operatorname{Cyl}(A\to B)$ is not a Hurewicz fibration.

## Proof

Let $D=\mathbb N$ be discrete and $F=\mathbb N^{\mathbb N}$ have the product topology of discrete factors. Take $X=D\times F$, $A=D$, $Y=F$ and $B=*$, with the two coordinate projections and the unique maps to $*$. This is a pullback because a pair of maps to $D$ and $F$ determines a unique continuous map to the product. The vertical maps $q$ and $p$ are product projections, up to the canonical identification $F=*\times F$. For any homotopy into the base of a product projection, keep the initial fiber coordinate constant in time to obtain a lift. Hence both vertical maps are Hurewicz fibrations.

Write $C=\operatorname{Cyl}(D\to *)$, with vertex $v$ and branch points $[n,t]$ at heights $t<1$. Write $M=\operatorname{Cyl}(D\times F\to F)$, with points $[n,a,t]$ for $t<1$ and attached vertices parametrized by $a\in F$. The comparison $m:M\to C$ sends $[n,a,t]$ to $[n,t]$ and every vertex to $v$. The coordinate map $M\to F$ sending $[n,a,t]$ and vertex $a$ to $a$ is continuous, since the maps on each side of the defining pushout are continuous and agree at height one.

There is a continuous homotopy $H:C\times[0,1]\to C$ from the constant map at $v$ to the identity, given on branch $n$ by
$$
H([n,t],s)=[n,1-s(1-t)],
$$
and constant at $v$ when its first argument is $v$. Indeed the branch formulas give a continuous map from $D\times[0,1]$ to the compact-open path space by the exponential law for the compact interval. At $t=1$ all paths are the constant path at $v$, so this map and the vertex path descend to $C$. Evaluation is continuous for the compact-open topology on paths from the interval, giving the required homotopy.

If $m$ were a Hurewicz fibration, the homotopy $(a,z,s)\mapsto H(z,s)$ on the test space $F\times C$ would lift from the initial map sending $(a,z)$ to vertex $a$ of $M$. In a lifted path, every coordinate of the map to $F$ is constant because a continuous map from the connected time interval to discrete $\mathbb N$ is constant. The endpoint over $(a,[n,t])$ with $t<1$ must therefore be $[n,a,t]$: its base fixes $n,t$ and its fiber coordinate fixes $a$.

The function $M\to\mathbb R$ given by $[n,a,t]\mapsto(1-t)a(n)$ and zero on the vertices is continuous. On the cylinder before attachment this follows from discreteness of $D$ and continuity of evaluation at each fixed coordinate of $F$, and the formula agrees with zero at the attaching end. Composing with the supposed lifted endpoint yields a continuous function $L:F\times C\to\mathbb R$ with $L(a,[n,t])=(1-t)a(n)$. Let $0\in F$ be the zero sequence. Continuity at $(0,v)$ gives product neighborhoods $U$ of $0$ and $V$ of $v$ on which $L$ is bounded above by some $B$. The neighborhood $U$ contains a basic neighborhood restricting only finitely many coordinates, so there is an $n$ for which every sequence supported only at $n$ belongs to $U$. Continuity of the $n$th branch at height one gives $t<1$ with $[n,t]\in V$. Choose a sequence in $U$ supported at $n$ with $a(n)>B/(1-t)$. Then $L(a,[n,t])>B$, a contradiction.

## Lean statements

`OMA.S_mo_39615.main` states the proposed implication for a pullback square. `OMA.Mo39615.comparison_not_fibration` proves the lifting obstruction above, and `OMA.disproof` applies it to the product square. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-39615/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-39615/proof.lean)
