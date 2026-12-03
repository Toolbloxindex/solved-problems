# The spatial Laplacian and the weak time derivative of an H²-valued product

Let $I=(a,b)$ with $a<b$. Suppose a time-space product $u=fg$ already lies in $H^1(I;H^2(\mathbb R))$, with weak time derivative $v$ in $L^2(I;H^2(\mathbb R))$. Then the spatial Laplacian of $u$ lies in $H^1(I;L^2(\mathbb R))$, and its weak time derivative equals the spatial Laplacian of $v$ almost everywhere. The product regularity from the separate hypotheses on $f$ and $g$ is outside this result.

## Proof

Write $X=L^2(\mathbb R)$ and represent a spatial $H^2$ function by the triple of the function and its first and second weak derivatives in $X\times X\times X$. Let $P$ be the bounded linear projection of a triple onto its third coordinate. On the spatial Sobolev graph this coordinate is the spatial Laplacian.

The triple-valued maps $u$ and $v$ belong to $L^2(I;X\times X\times X)$, so $Pu$ and $Pv$ belong to $L^2(I;X)$. Since $I$ has finite measure, both original maps are also integrable. For each scalar smooth compactly supported test function $\varphi$ on $I$, the functions $\varphi$ and $\varphi'$ are bounded. Hence the products $\varphi' u$ and $\varphi v$ are Bochner integrable on $I$.

By the weak derivative identity for $u$, followed by bounded linearity of $P$,

$$
\int_I \varphi'(t)Pu(t)\,dt
= P\left(\int_I \varphi'(t)u(t)\,dt\right)
= -P\left(\int_I \varphi(t)v(t)\,dt\right)
= -\int_I \varphi(t)Pv(t)\,dt.
$$

Thus $Pv$ is the $L^2(I;X)$ weak time derivative of $Pu$. The graph identifications give $Pu=\Delta u$ and $Pv=\Delta v$ almost everywhere, which proves the asserted commutation.

The official LeftToSolve checker verified the exact formal statement in Lean 4. Found with AI assistance and verified in Lean 4.
