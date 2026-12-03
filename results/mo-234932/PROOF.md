# An invertible Hilbert-space operator whose images are not a basic sequence in the rapid-decay topology

Partition the nonnegative indices into chains
$$
j_{k,t}=(2k+1)2^t-1,\qquad k,t\ge0.
$$
Define $F$ to send $e_{j_{k,t}}$ to $e_{j_{k,t+1}}$ for $t<2k+2$ and to zero otherwise. Distinct nonzero images are distinct unit vectors. Hence $\|F\|_{\ell^2}\le1$, and $T=I-\tfrac12F$ is continuously invertible on $\ell^2$ by its Neumann series.

The weight $j+1$ doubles on each shift, so $F$ is continuous for the weighted supremum norms defining the rapidly decreasing sequence space $s$. The backward shift along the same active edges is continuous there as well, by the same weight calculation. The coordinate formula extends to sequences of polynomial growth, and on this space the forward shift is the transpose of the backward shift for the series pairing. It is therefore continuous for the strong dual topology, since a continuous linear map takes bounded sets of $s$ to bounded sets. These give the required compatible actions of $T$.

On each finite active chain, the original unit vectors on that chain belong to the span of their images under $T$. Starting just beyond the last shift, one can recover the unit vectors backward by substitution. Every other unit vector is fixed. Thus the closed span contains the sequence $g_j=2^{-(j+1)}$, which is rapidly decreasing and is the limit of its ordinary finite truncations.

Suppose $g$ were a convergent expansion in the ordered sequence $(Te_j)$ with coefficients $c_j$. Comparing coordinates forces $(I-\tfrac12 F)c=g$. On a chain the first coefficient is $2^{-(2k+1)}$ and each subsequent one is at least half the preceding one, since $g_j>0$. At $t=2k+1$, it follows that $c_{j_{k,t}}\ge 2^{-2t}$. Now truncate the expansion just before $j=j_{k,t+1}$. Its $j$th coordinate is $-c_{j_{k,t}}/2$, while $g_j>0$. The error in the weighted supremum norm with weight $(j+1)^2$ is at least
$$
(j+1)^2 c_{j_{k,t}}/2\ge (2^{t+1})^2,2^{-2t}/2=2.
$$
These truncation indices tend to infinity as $k$ increases, so the expansion cannot converge in $s$. Thus the images of the unit vectors fail to be a basic sequence in their closed span. [Original MathOverflow problem](https://mathoverflow.net/questions/234932)
