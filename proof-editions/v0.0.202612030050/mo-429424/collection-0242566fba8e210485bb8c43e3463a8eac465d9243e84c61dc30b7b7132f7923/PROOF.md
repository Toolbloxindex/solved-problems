# A bijection for the complex points in the cluster chart example

## Source and exact scope

Vivek Shende's MathOverflow problem asks which algebraic varieties arise as intersections of finitely many cluster charts. Its example takes the two charts of $V=\{(x,y)\in\mathbb C^2:xy+1\ne 0\}$ obtained by requiring $x\ne 0$ in one chart and $y\ne 0$ in the other. The problem describes their intersection as isomorphic to $\mathbb C^*\times(\mathbb C^*\setminus\{1\})$, where $\mathbb C^*=\mathbb C\setminus\{0\}$. [MathOverflow problem 429424](https://mathoverflow.net/questions/429424)

The statement submitted by @Genbox appears in the upstream Lean repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6`. It gives a supporting result for the example. On the common complex points of the two charts, keeping the first coordinate and replacing the second by the product of the original coordinates plus one gives a bijection onto the pairs whose first coordinate is nonzero and whose second coordinate avoids zero and one. The conclusion concerns sets of points. The isomorphism in the example also requires regularity of the maps.

**Theorem.** Let
$$
S=\{(x,y)\in\mathbb C^2:x\ne0,\ y\ne0,\ xy+1\ne0\},
\qquad
T=\{(u,v)\in\mathbb C^2:u\ne0,\ v\ne0,\ v\ne1\}.
$$
There exists a bijection $e:S\to T$ such that for every $(x,y)\in S$,
$$
e(x,y)=(x,xy+1).
$$

## Proof

Define $f:S\to T$ by $f(x,y)=(x,xy+1)$. For $(x,y)\in S$, the first coordinate $x$ and the second coordinate $xy+1$ are nonzero by the defining conditions of $S$. If $xy+1=1$, cancellation of $1$ in the additive group of $\mathbb C$ gives $xy=0$. Since $\mathbb C$ is a field and both $x$ and $y$ are nonzero, their product is nonzero. Thus $xy+1\ne1$, which verifies the last condition of $T$.

Define $g:T\to S$ by
$$
g(u,v)=\left(u,\frac{v-1}{u}\right).
$$
For $(u,v)\in T$, we have $u\ne0$ and $v\ne1$. The first coordinate is therefore nonzero and the second is a quotient of two nonzero complex numbers, since $v\ne1$ implies $v-1\ne0$. For the last condition of $S$, commutativity of multiplication and cancellation of the nonzero factor $u$ give
$$
u\frac{v-1}{u}+1
=\left(\frac{v-1}{u}\right)u+1
=(v-1)+1
=v.
$$
This is nonzero by the defining condition $v\ne0$ of $T$.

For $(x,y)\in S$, the first coordinate of $g(f(x,y))$ is $x$. Its second coordinate is
$$
\frac{(xy+1)-1}{x}=\frac{xy}{x}=\frac{yx}{x}=y,
$$
by additive cancellation, commutativity of multiplication, and cancellation of the nonzero factor $x$. For $(u,v)\in T$, the first coordinate of $f(g(u,v))$ is $u$, and its second coordinate is $u((v-1)/u)+1=v$ by the calculation above. In each composition, equality of both coordinates gives equality of the pairs and hence equality in the corresponding subset. Thus $g$ and $f$ are inverse functions, and taking $e=f$ gives the stated formula at every point of $S$.

## Lean statements

- `OMA.S_mo_429424.main` states the existence of an equivalence between the subtypes representing $S$ and $T$ and specifies its forward value at every point. [Lean statement](statement.lean)
- `chart_inverse_recovers_y` states that $((xy+1)-1)/x=y$ for complex $x,y$ with $x\ne0$. [Lean proof](proof.lean)
- `OMA.solution` proves the type of `OMA.S_mo_429424.main` by constructing the two maps, checking the subset conditions, and verifying both inverse identities and the forward formula. [Lean proof](proof.lean)
