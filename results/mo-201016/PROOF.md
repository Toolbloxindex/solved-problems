# A disconnected closed fiber despite an irreducible generic fiber

A flat proper morphism of Noetherian schemes of finite type over a field can have an irreducible one-dimensional generic fiber and a disconnected closed fiber, even over an integral base.

## Proof

Take the map $\mathbb A^1_{\mathbb Q}\to\mathbb A^1_{\mathbb Q}$ with $s=t^2$, and compose it with projection from the projective line over $\mathbb Q[t]$. Explicitly,

$$
\mathbb P^1_{\mathbb Q[t]}\longrightarrow\operatorname{Spec}\mathbb Q[t]\longrightarrow\operatorname{Spec}\mathbb Q[s].
$$

The second arrow is finite flat because $\mathbb Q[t]$ is free over $\mathbb Q[s]$ on $1,t$. The first arrow is proper and flat, using the two usual affine-line charts for flatness. Their composite is therefore proper and flat. Both schemes are Noetherian and of finite type over $\mathbb Q$, and the target is integral.

Over the generic point the intermediate algebra is $\mathbb Q(s)[t]/(t^2-s)$. It is a field, since the valuation at $s=0$ makes $s$ a nonsquare in $\mathbb Q(s)$. The generic fiber is its projective line and is irreducible of dimension one. In contrast, the fiber at $s=1$ has intermediate algebra $\mathbb Q[t]/(t^2-1)\cong\mathbb Q\times\mathbb Q$. Its projective line is the disjoint union of two copies of $\mathbb P^1_{\mathbb Q}$ and is disconnected. The example uses ordinary irreducibility of the generic fiber, as required in the source problem.

[Source problem on MathOverflow](https://mathoverflow.net/questions/201016)
