# A scheme counterexample to lifting compatible $k[[t]]$- and $W(k)$-points to $W(k)[[t]]$ for every algebraically closed field $k$ of prime characteristic $p$

## Source and exact scope

Huy Dang's 2020 MathOverflow problem asks for literature on when two deformations of the same moduli point arise from a single deformation over $W(k)[[t]]$. One deformation is over $k[[t]]$ and the other is over $W(k)$, the ring of $p$-typical Witt vectors of $k$. Dang sought a simultaneous deformation to transfer a property by reduction. [MathOverflow problem](https://mathoverflow.net/questions/363557)

A comment from 19 June 2020 already gave the obstruction through the example $\operatorname{Spf}(W(k)[[t]]/(pt))$. In the quotient, $pt=0$. Evaluation at $t=0$ sends $p$ to the nonzero element $p\in W(k)$, and reduction modulo $p$ sends $t$ to the nonzero series $t\in k[[t]]$. A ring map lifting both reductions would therefore send $p$ and $t$ to nonzero elements with zero product in the domain $W(k)[[t]]$. A later comment identifies the quotient with the fiber product used below and discusses lifting under formal smoothness. [Counterexample comment](https://mathoverflow.net/questions/363557#comment917197_363557) · [Formal smoothness comment](https://mathoverflow.net/questions/363557#comment917233_363557)

For each algebraically closed field $k$ of prime characteristic $p$, two deformations of a common point on a scheme can fail to come from a single deformation over $W(k)[[t]]$. The proof constructs an affine scheme from the two coefficient maps and gives the pair of points on that scheme. This is a supporting result for the source problem. The upstream Lean repository records the statement at commit `bae13e702bc14de9952c312ffa14ae91d061e711` (statement credited to @futurum-dev).

An $R$-point of a scheme $M$ is a morphism $\operatorname{Spec} R\to M$. A ring map $R\to S$ specializes an $R$-point to an $S$-point by precomposition with $\operatorname{Spec}S\to\operatorname{Spec}R$. Write $\epsilon:k[[t]]\to k$ for the power series constant coefficient and $\rho:W(k)\to k$ for the zeroth Witt coordinate. Write $\rho_*:W(k)[[t]]\to k[[t]]$ for coefficientwise application of $\rho$ and $\epsilon_W:W(k)[[t]]\to W(k)$ for evaluation at $t=0$.

**Counterexample.** For every prime $p$ and every algebraically closed field $k$ of characteristic $p$, there exist a scheme $M$, a $k[[t]]$-point $B$ of $M$, and a $W(k)$-point $C$ of $M$ with equal specializations along $\epsilon$ and $\rho$, respectively. For this pair, no $W(k)[[t]]$-point of $M$ specializes both to $B$ along $\rho_*$ and to $C$ along $\epsilon_W$.

## Proof

Fix $p$ and $k$ as above. Set $W=W(k)$ and take the fiber product of rings
$$
A=k[[t]]\times_k W
 =\lbrace (f,w)\in k[[t]]\times W : \epsilon(f)=\rho(w)\rbrace.
$$
The two coefficient maps are ring homomorphisms, so this is a subring of the product with componentwise operations. Let $M=\operatorname{Spec}A$. The projections $b:A\to k[[t]]$ and $c:A\to W$ define the points $B=\operatorname{Spec}(b)$ and $C=\operatorname{Spec}(c)$. By the defining condition on pairs in $A$, $\epsilon\circ b=\rho\circ c$. Contravariant functoriality of the spectrum gives equality of the two specializations over $k$.

Suppose a simultaneous lift $D$ exists. The affine spectrum correspondence identifies morphisms $\operatorname{Spec}R\to\operatorname{Spec}A$ with ring homomorphisms $A\to R$. Its surjectivity gives a ring homomorphism $d:A\to W[[t]]$ inducing $D$. Specialization corresponds to composing $d$ with the respective coefficient map, so injectivity of the correspondence gives
$$
\rho_*\circ d=b,\qquad \epsilon_W\circ d=c.
$$

Let $v=V(1)\in W$, where $V$ is the Verschiebung. In Witt coordinates, $V$ inserts a zero at coordinate $0$ and shifts the remaining coordinates up by one. Thus $\rho(v)=0$ and coordinate $1$ of $v$ is $1\in k$, which is nonzero. The pairs
$$
x=(t,0),\qquad y=(0,v)
$$
belong to $A$ because $t$ has zero constant coefficient and the zeroth Witt coordinate of $v$ is zero. Componentwise multiplication gives $xy=(t\cdot 0,0\cdot v)=0$. The series $t$ has coefficient $1$ in degree $1$, so $t\ne 0$. The equalities $\rho_*(d(x))=b(x)=t$ and $\epsilon_W(d(y))=c(y)=v$ show that both $d(x)$ and $d(y)$ are nonzero, since both coefficient maps send zero to zero.

The Witt vector ring of a perfect field of characteristic $p$ is an integral domain. Here Frobenius is injective because $k$ is a field and surjective because every polynomial $X^p-a$ with $a\in k$ has a root in the algebraically closed field $k$. Thus $W$ is a domain, and so is $W[[t]]$. If two nonzero series have first nonzero coefficients in degrees $i$ and $j$, the coefficient of degree $i+j$ in their product is the product of those two coefficients and is nonzero. Therefore $d(x)d(y)\ne 0$, contradicting $d(x)d(y)=d(xy)=d(0)=0$.

## Lean statements

- `OMA.S_mo_363557.point` defines an $R$-point as a morphism from the spectrum of $R$, and `OMA.S_mo_363557.specialize` defines specialization by precomposition with the spectrum map.
- `OMA.S_mo_363557.main` states that for every prime $p$ and every algebraically closed field $k$ of characteristic $p$, the universal lifting assertion for compatible pairs of points on schemes is false.
- The private helpers `affinePoint`, `affinePoint_specialize`, `affinePoint_injective`, and `affinePoint_surjective` construct affine points from ring maps and record the specialization, injectivity, and surjectivity properties of the affine spectrum correspondence used above.
- `OMA.solution` proves the type of `OMA.S_mo_363557.main` by constructing the fiber product and deriving the contradiction from $xy=0$.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
