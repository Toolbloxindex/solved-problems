### Reduction to a finite list

Let $d$ be the dimension, $r$ the Gorenstein index and $s=d+1-r$ the degree of the palindromic Ehrhart numerator. Smoothness means that primitive edge directions at each vertex form a basis of the affine lattice. In degrees zero and one the numerators are $1$ and $1+t$. If $d>2s$ and $s>0$, then $r>(d+2)/2>(d+3)/3$. The only case of [Lorenz and Nill, Theorem 3.2](https://arxiv.org/html/1303.2138v1) at that index is the unimodular simplex, which has degree zero. Thus positive-degree cases satisfy $d\leq 2s\leq 10$.

A degree-two Gorenstein polygon has one interior lattice point. Four vertices already give five lattice points together with that point. A smooth lattice triangle, written in the edge basis at one vertex, has vertices $(0,0),(a,0),(0,b)$. The primitive edge determinants at the other two vertices have absolute values $b/\gcd(a,b)$ and $a/\gcd(a,b)$, so $a=b$. The interior count $(a-1)(a-2)/2=1$ gives $a=3$. Thus in either case $\gamma_1=L_P(1)-5\geq0$. A point or segment has degree at most one.

In dimensions 3 through 10, Lorenz and Nill's Table 1 covers the required indices $r\geq\max(1,d-4)$. Their coordinate archive and Paffenholz's simple smooth reflexive archive supply 1,082 representatives. At dimension ten, the index-six case is $\Delta_5\times\Delta_5$.

### Exact checks

Normaliz 3.11.1 computes the Ehrhart series for each representative. The numerator is also reconstructed using the first $1+\lfloor s/2\rfloor$ lattice counts and palindromicity. A separate Python program obtains those counts using [Brion's vertex-cone identity, Theorem 2.2](https://numdam.org/articles/10.24033/asens.1572/) and exact Laurent coefficients. An independent Python program verifies integer coordinate bounds from the active facet inequalities and counts the lattice points directly. All three methods agree on each full numerator and gamma vector.

| Degree | Cases | Componentwise gamma minima |
| --- | ---: | --- |
| 0 | 8 | $(1)$ |
| 2 | 4 | $(1,2)$ |
| 3 | 25 | $(1,6)$ |
| 4 | 142 | $(1,12,6)$ |
| 5 | 903 | $(1,20,30)$ |

See the PDF for the complete reduction, counting formulas, catalogue coverage and replay instructions.
