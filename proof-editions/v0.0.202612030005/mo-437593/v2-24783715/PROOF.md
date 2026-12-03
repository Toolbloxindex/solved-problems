# A counterexample to flatness for tensor products of holomorphic germ rings

## Source and exact scope

Pelle Steffens asked whether the canonical map from the algebraic tensor product of two holomorphic germ rings to the ring of germs in the combined variables is flat. Write $H_n$ for the ring of germs at the origin of functions holomorphic near $0\in\mathbb C^n$. The map sends a simple tensor to the product of the germs in the two disjoint groups of variables. [MathOverflow 437593 (2022)](https://mathoverflow.net/questions/437593).

**Counterexample.** There are dimensions $n,m\ge0$ for which $H_{n+m}$ is not flat as a module over $H_n\otimes_{\mathbb C}H_m$ via that map. The witness is $n=m=1$.

## Proof

### A relation in the target

Let $H=H_1$, $R=H\otimes_{\mathbb C}H$, $S=H_2$, and write $\phi:R\to S$ for the map. In $H$ let $t$ and $e$ be the germs of $x$ and $\exp x$, respectively. Set
$$
a=e\otimes1-1\otimes e,\qquad b=t\otimes1-1\otimes t.
$$
The function $h(z)=(e^z-1)/z$ extends holomorphically to zero with $h(0)=1$. Thus $c(x,y)=e^y h(x-y)$ defines a germ in $S$. The exponential addition formula gives $\phi(a)=\phi(b)c$, including on the diagonal where both sides vanish. This produces the relation vector $(1,-c)$ on $\phi(a),\phi(b)$.

### What the relations in the source imply

The one-variable ring $H$ is a domain, for instance by the identity theorem on a sufficiently small connected disk. Let $L$ be its fraction field. The elements $t,e$ are algebraically independent. Indeed, if a polynomial $P(X,Y)$ satisfies $P(t,e)=0$, then $P(z,e^z)$ vanishes near zero and hence everywhere as an entire function. Fix any $z$. The one-variable polynomial $P(X,e^z)$ vanishes at each $z+2\pi i k$, $k\ge0$, by the periodicity of the exponential. These are distinct, so the polynomial is zero. Now for each $x\in\mathbb C$, the polynomial $P(x,Y)$ vanishes at all positive real values $e^u$ with real $u$, and is therefore also zero. Its coefficients as polynomials in $x$ vanish everywhere, proving $P=0$.

We claim that there is a complex-linear map $D:L\to L$ with
$$
D(tx)=tD(x),\qquad D(ex)=eD(x)+x.
$$
Use the field $K=\mathbb C(X,Y)$ of rational functions in two independent variables and the ring $E=L[\epsilon]/(\epsilon^2)$. Evaluation at $X=t$, $Y=e+\epsilon$ sends any nonzero polynomial to a unit in $E$: its constant part is nonzero by algebraic independence, and $v+\epsilon w$ with $v\ne0$ has inverse $v^{-1}-\epsilon wv^{-2}$. Hence evaluation extends to $K$. Reduction modulo $\epsilon$ is then a surjective $K$-linear map $E\to L$ with the induced scalar actions. Choose a $K$-linear section by lifting a basis of $L$ over $K$. Write the section as $x\mapsto x+\epsilon D(x)$. Its linearity with respect to the scalars $X,Y$ gives the two displayed identities, and complex scalars give complex linearity of $D$.

Extend the rule $\Delta(f\otimes g)=D(f)g$ linearly from simple tensors to $R$ with values in $L$. Let $\mu:R\to H$ be diagonal multiplication, $\mu(f\otimes g)=fg$. The two identities for $D$ give $\Delta(ar)=\mu(r)$ and $\Delta(br)=0$ for every $r\in R$, by first checking on simple tensors. For example, on $f\otimes g$ the two terms in $\Delta(a(f\otimes g))$ are $D(ef)g$ and $D(f)eg$, whose difference is $fg$. Consequently any relation $ar+bs=0$ in $R$ has $\mu(r)=0$. Evaluating $\phi(r)$ at the origin equals evaluating $\mu(r)$ at the origin, as follows on simple tensors and extends linearly. Thus the first coordinate of every source relation maps to a germ vanishing at the origin.

### Flatness contradicts the target relation

If $S$ were flat over $R$, tensoring the kernel sequence for $(a,b):R^2\to R$ would express every relation on $\phi(a),\phi(b)$ as a finite $S$-linear combination of images of source relations. The first coordinate of every such combination vanishes at the origin, since evaluation there is a ring homomorphism. The first coordinate of $(1,-c)$ is one. This contradiction proves the claim.

## Lean statements

`OMA.S_mo_437593.main` states flatness for every pair of dimensions, and `OMA.disproof` refutes it at $(1,1)$. The proof file establishes the divided-difference identity in `analytic_diagonal_relation`, constructs the linear operator in `field_direction`, and applies the flatness criterion in `diagonal_flat_obstruction`. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-437593/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-437593/proof.lean).
