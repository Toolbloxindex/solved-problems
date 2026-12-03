# A compact subgroup over an affinoid algebra with no integral conjugate

Over $K=\mathbb Q_2$ use the affinoid algebra $A=K\langle x,y\rangle/(xy)$. It can be represented as pairs in $K\langle x\rangle\times K\langle y\rangle$ with the same constant term, by restricting to the two axes. This representation has the quotient topology: given two such series, their sum minus the common constant is a continuous choice of preimage.

For $r,s\in\mathbb Z_2$, let
$$
L(r,s)=I+\frac{rx}{2}E_{12}+\frac{sy}{2}E_{21},
$$
where $E_{ij}$ are the matrix units. Because $xy=0$, multiplication of these matrices adds the two parameters, and inversion negates them. Their image is a compact subgroup of $\operatorname{GL}_2(A)$ as a continuous image of $\mathbb Z_2^2$.

Assume $g$ conjugates this subgroup into matrices with power-bounded entries, and let $g_0$ be its value at the common origin. Restrict $gL(1,0)g^{-1}$ to the $x$-axis. It is $I+x D(x)$, with $D(0)=g_0(E_{12}/2)g_0^{-1}$. On a Tate algebra the Gauss norm is multiplicative, so a power-bounded element has Gauss norm at most one. Restrictions preserve power boundedness, and bounding the coefficient of $x$ in every entry therefore bounds all entries of $D(0)$ by one. Restricting $gL(0,1)g^{-1}$ to the other axis likewise bounds every entry of $g_0(E_{21}/2)g_0^{-1}$ by one.

The trace of the product of these two constant matrices would have absolute value at most one by the ultrametric inequality. By conjugation invariance it is instead
$$
\operatorname{tr}\bigl((E_{12}/2)(E_{21}/2)\bigr)=1/4,
$$
which has $2$-adic absolute value four. Thus even the entrywise requirement for an integral conjugate is impossible. [Original MathOverflow problem](https://mathoverflow.net/questions/263439)
