# Dividing commutators by a central non-zero-divisor preserves the Jacobi identity

## Source and exact scope

The MathOverflow problem asks about deformation quantization of a Poisson bracket without a star product. This supporting result, formalized with Codex and submitted by @Genbox, isolates the Jacobi identity for a normalized commutator. It assumes an associative product and a commutator already divisible by a central non-zero-divisor. [MathOverflow problem](https://mathoverflow.net/questions/239685)

In an associative ring $R$ with identity, write $[x,y]=xy-yx$ for the commutator. An element $h$ is central if $hx=xh$ for every $x\in R$. The non-zero-divisor condition used here is that $hx=0$ implies $x=0$. Division by $h$ is expressed by a function $\beta\colon R\times R\to R$ satisfying $h\beta(x,y)=[x,y]$ for every $x,y$. The existence of this function is a hypothesis.

**Theorem.** For every associative ring $R$ with identity, every $h\in R$, and every function $\beta\colon R\times R\to R$, suppose that

- $hx=xh$ for all $x\in R$,
- $hx=0$ implies $x=0$ for all $x\in R$, and
- $h\beta(x,y)=xy-yx$ for all $x,y\in R$.

Then for all $x,y,z\in R$,

$$
\beta(\beta(x,y),z)+\beta(\beta(y,z),x)+\beta(\beta(z,x),y)=0.
$$

## Proof

Fix $x,y,z\in R$. First, two left multiplications by $h$ turn a nested application of $\beta$ into a nested commutator. The defining equation applies to the pair $(\beta(x,y),z)$ because both entries belong to $R$. By that equation and distributivity,

$$
h\bigl(h\beta(\beta(x,y),z)\bigr)
=h\bigl(\beta(x,y)z-z\beta(x,y)\bigr)
=h\bigl(\beta(x,y)z\bigr)-h\bigl(z\beta(x,y)\bigr).
$$

Associativity gives $h(\beta(x,y)z)=(h\beta(x,y))z$. Centrality gives $hz=zh$, so $h(z\beta(x,y))=(hz)\beta(x,y)=(zh)\beta(x,y)=z(h\beta(x,y))$. Substituting $h\beta(x,y)=[x,y]$ gives

$$
h\bigl(h\beta(\beta(x,y),z)\bigr)=[x,y]z-z[x,y]=[[x,y],z].
$$

Let $S$ be the sum of the three nested applications of $\beta$ in the theorem. Distributing both left multiplications over the sum and applying the preceding identity to $(x,y,z)$, $(y,z,x)$, and $(z,x,y)$ gives

$$
h(hS)=[[x,y],z]+[[y,z],x]+[[z,x],y].
$$

By distributivity and associativity, the three commutators on the right expand to

$$
\begin{aligned}
&(xyz-yxz-zxy+zyx)\\
{}+{}&(yzx-zyx-xyz+xzy)\\
{}+{}&(zxy-xzy-yzx+yxz).
\end{aligned}
$$

Here $xyz$ denotes $(xy)z=x(yz)$, and likewise for the other products. Each ordered product occurs once with a plus sign and once with a minus sign. Since addition in a ring is commutative, the terms cancel in pairs. This is the polynomial identity verified by Lean's `noncomm_ring` tactic, which preserves the order of factors in each product.

Thus $h(hS)=0$. Applying the non-zero-divisor hypothesis to $hS$ gives $hS=0$, and applying it to $S$ gives $S=0$.

## Lean statements

- `OMA.S_mo_239685.main` states the Jacobi identity for $\beta$ under the three hypotheses on $h$ and $\beta$. [Lean statement](statement.lean)
- The private lemma `mo_239685_nested_commutator` states that two left multiplications by $h$ turn one nested application of $\beta$ into the corresponding nested commutator. It uses centrality and the defining equation for $\beta$.
- `OMA.solution` proves the full statement of `OMA.S_mo_239685.main` by reducing the identity to the sum of three ordinary nested commutators. [Lean proof](proof.lean)
