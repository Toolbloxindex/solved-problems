# No complex algebra isomorphism exists between $\mathbb{C}[x]$ and $\mathbb{C}[t,t^{-1}]$

## Source and exact scope

The MathOverflow problem by mukhujje starts from a sufficient condition for a one-dimensional ring to be a polynomial ring and asks more generally when a ring $R$ is a polynomial ring over a field. [MathOverflow problem](https://mathoverflow.net/questions/237449)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox). Here $\mathbb{C}[x]$ is the ordinary polynomial algebra in one indeterminate, and $\mathbb{C}[t,t^{-1}]$ consists of finite sums of powers of $t$ with integer exponents and complex coefficients. Both algebras include $\mathbb{C}$ as the constant polynomials. A $\mathbb{C}$-algebra isomorphism preserves these scalar embeddings.

There is no way to identify these two rings by a ring isomorphism that fixes every complex constant. This is a supporting result for the source problem, showing how units distinguish this particular pair with its given scalar embeddings.

**Theorem.** There is no $\mathbb{C}$-algebra isomorphism from $\mathbb{C}[x]$ to $\mathbb{C}[t,t^{-1}]$.

## Proof

Suppose $e\colon \mathbb{C}[x]\to \mathbb{C}[t,t^{-1}]$ is a $\mathbb{C}$-algebra isomorphism. The Laurent monomial $t$ is a unit with inverse $t^{-1}$. Its preimage $e^{-1}(t)$ is therefore a unit in $\mathbb{C}[x]$, since applying the inverse ring homomorphism to the two inverse identities gives $e^{-1}(t^{-1})$ as its inverse.

The polynomial unit criterion states that over a field the units of the polynomial ring are the nonzero constants. Indeed, if two polynomials multiply to $1$, both are nonzero and the degree of their product is the sum of their degrees because their leading coefficients have nonzero product. Their degrees must both be zero. Conversely, a nonzero constant has its scalar inverse in the field. Since $\mathbb{C}$ is a field, there is a $c\in\mathbb{C}$ such that $e^{-1}(t)$ is the constant polynomial with value $c$.

Apply $e$ to the constant polynomial with value $c$. Since $e$ preserves complex scalars, the image is the constant Laurent polynomial with value $c$. As the original polynomial is $e^{-1}(t)$, this image equals $t$. A constant Laurent polynomial is supported at exponent $0$, so its coefficient at exponent $1$ is $0$. The coefficient of $t$ at exponent $1$ is $1$. Equality would give $0=1$ in $\mathbb{C}$, a contradiction.

## Lean statements

- `OMA.S_mo_237449.main` states that the type of $\mathbb{C}$-algebra isomorphisms from $\mathbb{C}[x]$ to $\mathbb{C}[t,t^{-1}]$ has no element. [Lean statement](statement.lean)
- `OMA.solution` proves that same proposition. It uses `LaurentPolynomial.isUnit_T` for the unit property of Laurent monomials, `Polynomial.isUnit_iff` for the characterization of polynomial units, and `AlgEquiv.commutes` for preservation of scalars. For the contradiction it evaluates the finitely supported coefficient functions of the two Laurent polynomials at exponent $1$. [Lean proof](proof.lean)
