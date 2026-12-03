# The spatial Laplacian commutes with the weak time derivative of an H²-valued product

## Source and exact scope

The [2016 MathOverflow problem](https://mathoverflow.net/questions/249652) asks about applying the spatial Laplacian to $fg$, where $g\in H^1((a,b);H^2(\mathbb R))$ and $f$ is a smooth compactly supported multiplier on the time-space strip. The checked result is the commutation step for a supplied product and its supplied $H^2$-valued time derivative. All spaces are real and all integrals use Lebesgue measure. Spatial $H^2$ is the graph in $L^2(\mathbb R)^3$ consisting of a function and its first and second weak derivatives. Time weak derivatives are defined by the integral identity against smooth compactly supported scalar test functions.

**Theorem.** Let $a<b$, $I=(a,b)$, $g\in H^1(I;H^2(\mathbb R))$ with a specified $L^2(I;H^2(\mathbb R))$ weak time derivative, and $f\in C_c^\infty(I\times\mathbb R)$. Suppose $u\in H^1(I;H^2(\mathbb R))$ has function coordinate $f(t,x)g(t,x)$ for almost every $t$ and almost every $x$, and write $v\in L^2(I;H^2(\mathbb R))$ for its supplied weak time derivative. Then $\Delta u$ belongs to $H^1(I;L^2(\mathbb R))$ with weak time derivative equal almost everywhere to $\Delta v$.

## Proof

Write $E=L^2(\mathbb R)^3$ and $X=L^2(\mathbb R)$. Let $P:E\to X$ be projection onto the last coordinate. It is continuous and linear, and it gives the spatial Laplacian on the Sobolev graph. Since $\|Pw\|_X\le \|P\|\|w\|_E$, the maps $Pu$ and $Pv$ belong to $L^2(I;X)$. The original maps $u,v$ belong to $L^1(I;E)$ by Cauchy–Schwarz because $I$ has finite measure.

Let $\varphi\in C_c^\infty(I)$. Both $\varphi$ and $\varphi'$ are bounded by continuity and compact support, so $\varphi' u$ and $\varphi v$ are Bochner integrable. A bounded linear map commutes with the Bochner integral, by linearity on simple functions and continuity in the integrable norm. It also commutes with scalar multiplication. Thus the weak derivative identity for $u,v$ gives
$$
\begin{aligned}
\int_I\varphi'(t)Pu(t)\,dt
 &=P\left(\int_I\varphi'(t)u(t)\,dt\right)\\
 &=-P\left(\int_I\varphi(t)v(t)\,dt\right)\\
 &=-\int_I\varphi(t)Pv(t)\,dt.
\end{aligned}
$$
This makes $Pv$ an $L^2$ weak time derivative of $Pu$. Choosing it as the derivative in the conclusion gives the required almost-everywhere equality, since both spatial Laplacians are the last coordinates of the supplied triples.

## Lean statements

OMA.S_mo_249652.main states the result for the supplied graph-valued product and time derivative. The lemma mo249652_mapWeakDerivative proves that a bounded linear map preserves the $L^2$ weak time derivative identity on an open set of finite measure. OMA.solution proves the statement. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030010/results/mo-249652/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030010/results/mo-249652/proof.lean)
