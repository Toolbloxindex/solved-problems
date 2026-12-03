# An inseparable open-ball zero despite a nonzero Jacobian determinant at the origin

## Source and exact scope

The source asks whether the coordinates of a zero of a square power-series system over the integers of a local field must be separable over that field when the Jacobian determinant at the origin is nonzero. Here the local field is complete, locally compact, and ultrametric with a nontrivial norm. The extension used for evaluation is complete, algebraically closed, and ultrametric, contains the base isometrically, and has a dense set of elements algebraic over the base. The tested ball consists of elements integral over the base's integers and of norm less than one. [MathOverflow 348205 (2019)](https://mathoverflow.net/questions/348205).

**Counterexample.** There exist fields $K,C$ as above, an integer $n\ge0$, series $f_1,\ldots,f_n\in\mathcal O_K[[X_1,\ldots,X_n]]$ with nonzero Jacobian determinant at the origin, and a point $z$ of the integral open ball in $C^n$ at which all the series sum to zero, with some coordinate of $z$ inseparable over $K$.

## Proof

### The fields

Use $K=\mathbb F_2((t))$ with the $t$-adic norm. It is complete with nontrivial discrete valuation, ring of integers $\mathbb F_2[[t]]$, and finite residue field $\mathbb F_2$. In particular its ring of integers is compact, as the inverse limit of the finite rings modulo $t^j$, giving local compactness. Take $L=\overline K$ with the extended ultrametric norm, and $C$ its completion. This is a complete normed extension of characteristic two containing $K$ isometrically, and the image of $L$ gives a dense set of elements algebraic over $K$.

To check that $C$ is algebraically closed, first note that $|a^2-b^2|=|a-b|^2$ in characteristic two. Thus the image of the square map is closed, since convergence of squares makes the square roots Cauchy. It contains $L$, so it is all of $C$. Consequently $C$ is perfect. Let $F$ be any monic irreducible polynomial over $C$, of degree $d>0$, and choose a root $a$ in its splitting field with the extended norm. The roots are distinct by perfectness. Choose $\delta>0$ bounded by the distance from $a$ to every other root. Approximate the coefficients by a monic polynomial $G\in L[X]$ of degree $d$ so closely that $|G(a)|<\delta^d$. This is possible by density and the finite polynomial evaluation at $a$, since $F(a)=0$. All roots of $G$ lie in $L$, and factoring $G$ shows that at least one such root $b$ has $|a-b|<\delta$. Otherwise the product of the distances would be at least $\delta^d$. Krasner's lemma over the complete field $C$ gives $a\in C(b)=C$. Thus every monic irreducible polynomial has a root in $C$.

### The inseparable zero

Use $n=1$ and the polynomial $f(X)=X^3-tX$ as a formal power series over $\mathbb F_2[[t]]$. The degree-one term is $-t$, so the Jacobian at the origin is the nonzero $1\times1$ determinant $-t$. Choose $z\in C$ satisfying $z^2=t$. This root is integral over $\mathcal O_K$ by the monic equation $X^2-t=0$, and $|z|^2=|t|<1$. Lean checks the two nonzero coefficient contributions, at exponents one and three, so the sum of the formal series at $z$ is $z^3-tz=z(z^2-t)=0$.

A nonzero square in $K$ has even $t$-adic valuation, but $t$ has valuation one. Hence $X^2-t$ is irreducible over $K$ and is the minimal polynomial of $z$. In characteristic two its derivative vanishes, making $z$ inseparable over $K$. This is the required zero.

## Lean statements

`OMA.S_mo_348205.main` states the proposed separability implication and `OMA.disproof` refutes it. The auxiliary lemmas `squares_surjective` and `algClosed_of_perfect_denseRange` verify the completed extension, and `jacobian`, `series_zero` and `square_root_not_separable` check the witness. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-348205/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030012/results/mo-348205/proof.lean).
