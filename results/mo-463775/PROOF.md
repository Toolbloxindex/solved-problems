# Multiplicative convolution distributes over additive convolution on coefficient-one basis triples in integral group algebras of unital associative rings, with a counterexample in the second input for the integer index ring

## Source and exact scope

The 2024 MathOverflow problem “From group ring to ring ring?” asserts that the convolution induced by ring multiplication distributes over the one induced by ring addition throughout the integral group algebra. It asks whether this structure has been studied and whether the construction is adjoint to a forgetful functor. The basis identities and the counterexample are a supporting result about the distributivity assertion. The catalogue credits Nandor for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/463775)

For an associative ring $R$ with identity, write $\mathbb Z[R]$ for the group algebra of its additive group. Its elements are finite sums $\sum_{a\in R} c_a e^a$ with integer coefficients, where $e^a$ is the basis element with coefficient $1$ at $a$. Write $\cdot$ for the convolution defined by $e^a\cdot e^b=e^{a+b}$ and $\square$ for the convolution defined by $e^a\square e^b=e^{ab}$, extending both by $\mathbb Z$-bilinearity.

The Lean statement comes from upstream repository commit `8f600a3d734b37b0a7b6bcab7d4785da091f5631` (statement credited to @marcusbuffett). For each unital associative ring, the law holds in either input when all three elements are individual basis elements with coefficient $1$. For the integer index ring, an explicit triple violates the law in the second input, with coefficient $2$ in its first element.

**Counterexample.** There exist $x,y,z\in\mathbb Z[\mathbb Z]$ such that

$$
x\square(y\cdot z)\ne(x\square y)\cdot(x\square z).
$$

For every associative ring $R$ with identity and all $r,s,t\in R$, the following identities hold in $\mathbb Z[R]$.

$$
\begin{aligned}
e^r\square(e^s\cdot e^t)&=(e^r\square e^s)\cdot(e^r\square e^t),\\
(e^r\cdot e^s)\square e^t&=(e^r\square e^t)\cdot(e^s\square e^t).
\end{aligned}
$$

## Proof

### Products of single terms

Let $a,b\in R$ and $u,v\in\mathbb Z$. The two convolution products obey

$$
(u e^a)\cdot(v e^b)=(uv)e^{a+b},
\qquad
(u e^a)\square(v e^b)=(uv)e^{ab}.
$$

In the additive convolution the only pair of indices that can contribute is $(a,b)$, which contributes $uv$ at $a+b$. The multiplicative convolution uses the same coefficient functions in the monoid algebra of the multiplicative monoid of $R$. The pair $(a,b)$ contributes $uv$ at $ab$, and transferring the resulting coefficient function back gives $(uv)e^{ab}$. These formulas also apply when either coefficient vanishes, in which case every contribution is zero. The checked proof uses the corresponding single-term multiplication laws for the additive and multiplicative monoid algebras.

### Distributivity on basis elements

Fix a unital associative ring $R$ and elements $r,s,t\in R$. Setting the coefficients to $1$ in the single-term formulas turns the two sides of the first identity into $e^{r(s+t)}$ and $e^{rs+rt}$. Their indices agree by left distributivity in $R$. The two sides of the second identity become $e^{(r+s)t}$ and $e^{rt+st}$, whose indices agree by right distributivity in $R$.

### Counterexample over the integers

Take $R=\mathbb Z$ and choose $x=2e^0$ and $y=z=e^0$. These are finitely supported integer coefficient functions on $\mathbb Z$. Since $0+0=0$, the additive convolution gives $y\cdot z=e^0$. Since $0\cdot 0=0$ in the index ring, multiplicative convolution gives $x\square(y\cdot z)=2e^0$ and $x\square y=x\square z=2e^0$. Thus the right-hand side is $(2e^0)\cdot(2e^0)=4e^0$.

Equality of the two sides would imply equality of their coefficients at the index $0\in\mathbb Z$. Lean evaluates the two single-term coefficient functions at that index and normalizes the integer equality $2=2\cdot 2$ to false, since the right side is $4$. Thus the two coefficient functions differ.

## Lean statements

- `OMA.S_mo_463775.square` defines the second convolution by transporting the product from the multiplicative monoid algebra along the common coefficient representation.
- `OMA.S_mo_463775.main` conjoins both basis identities for every unital associative ring with the existence of a counterexample to distributivity in the second input in the integral group algebra of the additive group of $\mathbb Z$. [Lean statement](statement.lean)
- `mo463775_square_single` computes the second convolution of two single terms with arbitrary integer coefficients.
- `OMA.solution` proves the type of `OMA.S_mo_463775.main`, using that computation for the basis identities and the explicit counterexample. [Lean proof](proof.lean)
