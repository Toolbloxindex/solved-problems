# A counterexample to Euclidean ball-volume bounds from the sharp Sobolev inequality

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/396410) (2021).

**Counterexample.** There is a complete noncompact Riemannian three-manifold satisfying
$$
\|f\|_{L^6(dv)}^2\le C_{\mathrm E}\int |\nabla_g f|_g^2\,dv
$$
for every compactly supported smooth $f$, where $C_{\mathrm E}>0$ is the least constant for this inequality in Euclidean three-space. Yet it has a metric ball of strictly smaller volume than the Euclidean ball of the same positive radius.

## Proof

### A conformal metric and its Sobolev bound

For $x\in\mathbb R^3$, put $R=|x|^2$, $Q=x_1^2-x_2^2$, and $w=1+Q+R^3$. Take the metric $g=w^4 g_{\mathrm{Eucl}}$. Since $w\ge1-R+R^3\ge1/2$, the metric bounds Euclidean lengths below by a uniform positive multiple. Every metric Cauchy sequence therefore has a Euclidean limit, and the smooth positive weight bounds lengths above by a finite multiple on a neighborhood of that limit. This proves completeness. The space is noncompact because its metric topology is Euclidean. Its volume measure is $w^6\,dx$, and its gradient energy is $\int w^2|\nabla f|^2\,dx$. Also $\Delta w=42R^2\ge0$. For a compactly supported smooth $f$, integration by parts gives

$$
\int |\nabla(wf)|^2\,dx=\int w^2|\nabla f|^2\,dx-\int w\Delta w\,f^2\,dx.
$$

Apply the sharp Euclidean inequality in dimension three to $wf$. Its $L^6$ norm with respect to $dx$ equals the $L^6$ norm of $f$ for the metric volume. The energy identity bounds the Euclidean gradient term by the metric energy. This gives exactly the desired inequality with the Euclidean constant.

### Comparison of a small metric ball with a Euclidean ball

Put $P=x_1^2+x_2^2$, $s=(1,-1,0)$ and $p=(1,1,0)$. Define a polynomial map $F$ by $F_i(x)=x_i(1+A_i+B_i)$, where

$$
\begin{aligned}
A_i&=\tfrac{14}{9}Q-\tfrac89 Rs_i,\\
B_i&=\tfrac{341}{225}Q^2-\tfrac{1984}{2025}RP-\tfrac{R^2}{1000}
      -\tfrac{1504}{2025}RQs_i+\tfrac{824}{2025}R^2p_i.
\end{aligned}
$$

Set $D=R+\tfrac43 RQ+R(\tfrac65 Q^2-\tfrac{16}{45}RP-\tfrac{R^2}{1000})+R^4$. On substitution $x=r\theta$ for $|\theta|=1$, the first nonzero terms of $D-|F|^2$, $4w^4D-|\nabla D|^2$ and $\det DF-w^6$ are, respectively, $r^6/1000$, $r^6/50$ and $451r^4/27000$. Lean checks the coefficients at indices $0,1,2$ in $r^2$, expanding the displayed polynomials and the determinant of the derivative matrix. For the first two differences it checks the coefficients after removing an overall factor of $r^2$. The lower coefficients vanish and the coefficient at index $2$ gives the respective terms above. The remaining terms are uniformly of higher order on the compact unit sphere. Thus near zero, $|F|^2\le D$ and $|\nabla D|^2\le4w^4D$, and away from zero there $\det DF>w^6$.

The gradient estimate shows that $\sqrt D$ grows by at most metric length along paths from zero staying in that neighborhood. Indeed, $D\ge0$ there and $|\nabla\sqrt{D+\epsilon}|\le w^2$. Integrating along a piecewise smooth path and then letting $\epsilon\downarrow0$ gives the claim. Paths of sufficiently short length stay in the neighborhood because metric lengths bound Euclidean lengths below. Hence $F$ sends each sufficiently small metric ball at zero inside the Euclidean ball of the same radius. Since $DF_0=I$, $F$ is injective near zero. Change of variables now shows that the Euclidean volume of the image is strictly larger than the metric volume of the original ball, by the strict Jacobian inequality off zero. The image is contained in the Euclidean ball, giving the required strict comparison.

## Lean statements

- `OMA.S_mo_396410.main` states the problem. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-396410/statement.lean).
- `OMA.disproof` refutes that statement. [Proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030014/results/mo-396410/proof.lean).
