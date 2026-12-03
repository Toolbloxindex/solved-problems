# Zero-set indicators can have unbounded variation under uniform Sobolev bounds

On $(0,1)$ there are nonnegative smooth functions uniformly bounded in $H^2$ and in supremum norm whose zero-set indicators converge weak-* in $L^\infty$ to one, yet have unbounded total variation.

## Proof

For each $k\ge1$, choose $k$ disjoint closed intervals in $(0,1)$ with total length tending to zero. On each interval put a nonnegative smooth bump that is strictly positive in its interior and zero outside it. Let $v_k$ be the sum of those bumps. Multiply $v_k$ by any positive scalar $a_k$ small enough that both $\|a_kv_k\|_{H^2}$ and $\|a_kv_k\|_\infty$ are at most one. Call the result $f_k$. Positive scaling leaves the zero sets unchanged.

The indicator $\chi_k$ of the zero set equals one except on the union of the $k$ open intervals. For any integrable test function, its integral against $1-\chi_k$ tends to zero by absolute continuity of the integral, because the total length of those intervals tends to zero. This proves weak-* convergence to one.

The indicator drops from one to zero at the left endpoint of each interval and rises back to one at its right endpoint. Its distributional derivative on $(0,1)$ is a signed sum of point masses with coefficients $-1$ and $1$. All endpoints are distinct and interior, so the total variation is $2k$. In particular no uniform variation bound follows from the hypotheses.

[Source problem on MathOverflow](https://mathoverflow.net/questions/355109)
