# An infinite-dimensional simple Banach algebra that maps densely into its dual

There is an infinite-dimensional simple unital complex Banach algebra with a continuous injective bimodule map into its dual whose range is norm-dense. Simplicity here is algebraic, meaning that every nonzero two-sided ideal is the whole algebra.

## A weighted algebra of twisted polynomials

Fix $\theta=\sqrt2$ and let $e_j$, $j\in\mathbb Z^2$, be formal monomials with multiplication

$$
e_i e_j=\exp(2\pi i\theta i_2j_1)e_{i+j}.
$$

Bilinearity in the exponent verifies associativity, and $e_0$ is the identity. Write $w_0(j)=(1+|j_1|+|j_2|)^4$. Its reciprocal is summable on $\mathbb Z^2$, and the triangle inequality gives $w_0(i+j)\le16(w_0(i)+w_0(j))$. For finite coefficient families define $\|a\|=K\sup_j w_0(j)|a_j|$, with $K\ge32\sum_j w_0(j)^{-1}$. In the coefficient formula for a product, apply the weight inequality to each summand, then bound one weighted factor by its supremum and sum the other factor against the reciprocal weight. This gives $\|ab\|\le\|a\|\|b\|$.

Complete this algebra to $A$. As a Banach space, it is the space of coefficient families for which $K w_0(j)a_j$ tends to zero off finite sets. Thus the monomials remain linearly independent and $A$ is infinite dimensional.

## Simplicity and the map into the dual

Conjugations by $e_{(1,0)}$ and $e_{(0,1)}$ act on each coefficient by a unit-modulus phase. Every nonzero index has a nontrivial phase for at least one of the conjugations, by irrationality of $\theta$. Average each conjugation with the identity and iterate the two averages. On every nonzero index the resulting coefficient tends to zero, while the coefficient at zero is preserved. These operators are contractions in the weighted supremum norm. Convergence on finite sums therefore gives norm convergence on the completion to projection onto the constant coefficient.

For a nonzero element of a two-sided ideal, multiply by a monomial so that its coefficient at zero is nonzero. The averages remain in the ideal and converge to a nonzero scalar multiple of the identity. Invertible elements are open in the Banach algebra, so the ideal contains an invertible element and hence the identity.

Let $\tau$ take the coefficient at zero. It is a continuous trace, since the phase for opposite indices is unchanged when their order is reversed. The map $D(a)(b)=\tau(ab)$ is bounded by submultiplicativity and is a bimodule map by cyclicity of the trace. Testing against each opposite monomial reads a nonzero scalar multiple of the corresponding coefficient, so $D$ is injective. The same calculation shows that each coordinate functional lies in the range of $D$. Finite sums of coordinate functionals are norm-dense in the dual because the weighted coefficient description identifies $A$ isometrically with $c_0(\mathbb Z^2)$ and its dual with $\ell^1(\mathbb Z^2)$. This proves the claimed density.

[Source problem on MathOverflow](https://mathoverflow.net/questions/485384)
