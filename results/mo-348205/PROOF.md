# An inseparable zero with nonzero Jacobian at the origin

Let $K=\mathbb F_2((t))$, with its $t$-adic absolute value, and let $C$ be its completed algebraic closure. The polynomial $f(X)=X^3-tX$ has coefficients in the ring of integers $\mathbb F_2[[t]]$. Its derivative at the origin equals $-t$, which is nonzero.

Choose $z\in C$ with $z^2=t$. This root lies in the integral closure of the ring of integers because it satisfies the monic polynomial $X^2-t$. It also satisfies $|z|^2=|t|<1$. Substituting gives $f(z)=z(z^2-t)=0$, so $z$ is a zero in the required open ball.

The valuation of $t$ is one, while the valuation of any nonzero square in $K$ is even. Thus $X^2-t$ is irreducible over $K$ and is the minimal polynomial of $z$. In characteristic two its derivative vanishes, and $z$ is inseparable over $K$. A one-variable example therefore refutes the proposed implication for square systems. [Original MathOverflow problem](https://mathoverflow.net/questions/348205)
