Write $A=H'$ and let $\rho(x)$ act on $A$ by conjugation by $x$. These operators commute because $A$ is abelian and the action factors through the abelian quotient $H/A$. On $H/A$, the norm is a homomorphism. If it is nontrivial, its kernel has index at least two, so the root proportion in $H$ is at most one half.

Otherwise, the norm takes its values in $A$, which we write additively. Choose $y$ with $N(y)\ne1$ and put $F_y(x)=N(yx)-N(x)$. In the semidirect product $H\rtimes C_n$, with a generator acting by $\phi$, expanding this difference gives
$$
F_y(x)=N(y)+\sum_{j=0}^{n-2}g_j(x).
$$
Here $P_j(x)=\prod_{i=0}^{j-1}\phi^i(x)$, $R_j=\rho\circ P_j$, and
$$
g_j(x)=R_j(x)d_j(x),\qquad
d_j(x)=\sum_{i=j+1}^{n-1}\rho(P_i(y))[\phi^j(x),\phi^i(y)].
$$
The paper derives the expansion from the ordered product and the commutator identity $[uv,w]=u[v,w]u^{-1}[u,w]$. The same identity gives
$$
g_j(xh)=R_j(h)g_j(x)+R_{j+1}(x)R_j(h)d_j(h).
$$
Each $R_j$ is a homomorphism into the commuting group $\rho(H)$. Thus the difference $F(xh)-R_k(h)F(x)$ removes the $g_k(x)$ and $R_k(x)a$ terms from an expression with no lower index. Translation adds only terms of the form $R_{j+1}(x)b$. Apply this in ascending order for $k=0,\ldots,n-2$, choosing $h$ with a nonzero difference whenever possible.

Each step at most doubles the size of the support. If all differences at some step are zero, then $F(h)=R_k(h)F(1)$ for every $h$, so a nonzero $F$ has full support. If every step succeeds, the last nonzero function is $R_{n-1}(x)a$ and also has full support. Since $F_y(1)\ne0$, its support has at least $2^{-(n-1)}|H|$ elements. Each such element is a nonroot of $N$ or lies in a left translate of its nonroot set. The nonroot set therefore has size at least $2^{-n}|H|$.

For the subgroup bound, take $\phi=\mathrm{id}$. All nonroots of $x^n=1$ lie in $H_n(G)$. Their count gives the index bound when the subgroup is nontrivial.
