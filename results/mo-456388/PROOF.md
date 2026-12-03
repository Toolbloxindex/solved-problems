# A vanishing pairing in the multiplier algebra

Let $A$ be a complex C*-algebra whose dual has the Dunford–Pettis property. Let $y_n\in A^*$ tend weakly to zero and let $x_n\in M(A)$ tend to zero in the topology of pointwise convergence on $A^*$. Then $\langle x_n,y_n\rangle\to0$.

## Proof

The Dunford–Pettis property of $A^*$ gives $y_n(a_n)\to0$ whenever $a_n$ is weakly null in $A$. Indeed the canonical image of such a sequence is weakly null in $A^{**}$, since any continuous functional on $A^{**}$ restricts to one on $A$.

Uniform boundedness gives $\sup_n\|x_n\|<\infty$. For a fixed positive contraction $e\in A$, write $R_e(a)=(1-e)a(1-e)$ in the unitization. The pairing $\langle x_n,y_n\rangle-\langle x_n,y_n\circ R_e\rangle$ is the evaluation of $y_n$ on $ex_n+x_ne-ex_ne\in A$. That sequence is weakly null because its evaluation against any fixed $y\in A^*$ is the evaluation of $x_n$ against the fixed functional $y\circ(1-R_e)$. Consequently the difference tends to zero for each fixed $e$.

If the desired pairings did not tend to zero, their moduli would be bounded below by a positive number along an infinite subsequence. Starting from $e_0=0$, construct increasing positive contractions $e_j$ of norm less than one, indices $n_j\ge j$, and positive contractions $z_j$ as follows. The preceding fixed-cutoff estimate lets us take $n_j$ so late that the residual pairing with $y_{n_j}\circ R_{e_j}$ is still bounded below. Uniform boundedness of the multipliers bounds the norm of this functional below by a constant independent of $j$. Decomposition of a contraction into a linear combination of four positive contractions gives a positive contraction $z_j$ on which the residual functional is bounded below in modulus by a fixed positive constant.

Choose $e_{j+1}\ge e_j$ so that $(e_{j+1}-e_j)z_j(e_{j+1}-e_j)$ approximates $R_{e_j}(z_j)$ in norm closely enough to keep half of that lower bound. Such a cutoff can be obtained from a positive contractive approximate unit $u_\lambda$ by taking

$$
e_{j+1}=e_j+s(1-e_j)^{1/2}u_\lambda(1-e_j)^{1/2}
$$

with $s<1$ sufficiently close to one and $\lambda$ sufficiently far out. This is in $A$, dominates $e_j$, and is bounded above by $s+(1-s)e_j$ in the unitization, which has norm less than one. The approximation follows because all intermediate products involving $z_j$ lie in $A$.

Set $c_j=e_{j+1}-e_j$ and $b_j=c_jz_jc_j$. In the unitization $0\le b_j\le c_j^2\le c_j$. Every finite sum of the $c_j$ is at most one by telescoping over a larger initial interval. Thus every finite sum of the $b_j$ has norm at most one. For each fixed functional $y$, all finite subset sums of $y(b_j)$ are bounded. Separating positive and negative real and imaginary parts shows $\sum_j|y(b_j)|<\infty$. In particular $b_j\to0$ weakly. The Dunford–Pettis property applied to $y_{n_j}$ and $b_j$ now gives $y_{n_j}(b_j)\to0$, contradicting the lower bound from the construction.

[Source problem on MathOverflow](https://mathoverflow.net/questions/456388)
