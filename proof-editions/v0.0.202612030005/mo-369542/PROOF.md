# Higher Tor vanishes for coherent sheaves pulled back from opposite factors

Let $X,Y$ be schemes over $\mathbb C$ with coherent sheaves $E,F$ respectively, and write $p,q$ for the projections from $X\times_{\mathbb C}Y$. Then the higher Tor groups of $p^*E$ and $q^*F$ vanish at every stalk of the product. The official LeftToSolve checker verified the argument in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/369542)

The assertion is local on the product. Restrict to a product of affine opens $\operatorname{Spec}A\times\operatorname{Spec}B$, write $k=\mathbb C$ and $R=A\otimes_k B$, and let $M,N$ be the modules defining the two sheaves on these opens. The inverse images correspond to $M\otimes_k B$ and $A\otimes_k N$ as $R$-modules.

Choose a free resolution $P_\bullet\to M$ over $A$. Tensoring over the field $k$ with $B$ is exact and takes each free $A$-module to a free $R$-module. Thus $P_\bullet\otimes_k B$ is a free resolution of $M\otimes_k B$ over $R$. In every degree there is a compatible isomorphism

$$
(P_\bullet\otimes_k B)\otimes_R(A\otimes_k N)\cong P_\bullet\otimes_k N.
$$

The latter complex is exact in positive degrees because tensoring over $k$ with any vector space is exact. This gives vanishing of the higher Tor groups over $R$. Localizing at a prime of $R$ is also exact, takes the free resolution to one over the local ring and commutes with the tensor product. Hence the Tor groups of the two stalks vanish in all positive degrees. Such affine products cover $X\times_kY$, proving the result.
