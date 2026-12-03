# Sharp Euclidean Sobolev inequality with a smaller metric ball

There is a complete noncompact Riemannian three-manifold satisfying the stated Sobolev inequality with the optimal Euclidean constant and having a ball of strictly smaller volume than the Euclidean ball of the same radius. The official LeftToSolve checker verified the example in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/396410)

## A conformal metric and its Sobolev bound

For $x\in\mathbb R^3$, put $R=|x|^2$, $Q=x_1^2-x_2^2$, and $w=1+Q+R^3$. Take the metric $g=w^4 g_{\mathrm{Eucl}}$. Since $w\ge1-R+R^3\ge1/2$, the metric bounds Euclidean lengths below by a uniform positive multiple and is complete. Its volume measure is $w^6\,dx$, and its gradient energy is $\int w^2|\nabla f|^2\,dx$. Also $\Delta w=42R^2\ge0$. For a compactly supported smooth $f$, integration by parts gives

$$
\int |\nabla(wf)|^2\,dx=\int w^2|\nabla f|^2\,dx-\int w\Delta w\,f^2\,dx.
$$

Apply the sharp Euclidean inequality in dimension three to $wf$. Its $L^6$ norm with respect to $dx$ equals the $L^6$ norm of $f$ for the metric volume. The energy identity bounds the Euclidean gradient term by the metric energy. This gives exactly the desired inequality with the Euclidean constant.

## Comparison of a small metric ball with a Euclidean ball

Put $P=x_1^2+x_2^2$, $s=(1,-1,0)$ and $p=(1,1,0)$. Define a polynomial map $F$ at zero by $F_i(x)=x_i(1+A_i+B_i)$, where

$$
\begin{aligned}
A_i&=\tfrac{14}{9}Q-\tfrac89 Rs_i,\\
B_i&=\tfrac{341}{225}Q^2-\tfrac{1984}{2025}RP-\tfrac{R^2}{1000}
      -\tfrac{1504}{2025}RQs_i+\tfrac{824}{2025}R^2p_i.
\end{aligned}
$$

Set $D=R+\tfrac43 RQ+R(\tfrac65 Q^2-\tfrac{16}{45}RP-\tfrac{R^2}{1000})+R^4$. On substitution $x=r\theta$ for $|\theta|=1$, the first nonzero terms of $D-|F|^2$, $4w^4D-|\nabla D|^2$ and $\det DF-w^6$ are, respectively, $r^6/1000$, $r^6/50$ and $451r^4/27000$. These follow by multiplying the displayed polynomials and the entries of the derivative matrix. The remaining terms are uniformly of higher order on the compact unit sphere. Thus near zero, $|F|^2\le D$ and $|\nabla D|^2\le4w^4D$, and away from zero there $\det DF>w^6$.

The gradient estimate shows that $\sqrt D$ grows by at most metric length along paths from zero staying in that neighborhood. This follows by integrating the estimate for $\sqrt{D+\epsilon}$ and then taking $\epsilon\downarrow0$. Paths of sufficiently short length stay in the neighborhood because metric lengths bound Euclidean lengths below. Hence $F$ sends each sufficiently small metric ball at zero inside the Euclidean ball of the same radius. Since $DF_0=I$, $F$ is injective near zero. Change of variables now shows that the Euclidean volume of the image is strictly larger than the metric volume of the original ball, by the strict Jacobian inequality off zero. The image is contained in the Euclidean ball, giving the required strict comparison.
