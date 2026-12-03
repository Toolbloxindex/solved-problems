# Only $I$ and $-I$ in $\mathrm{SL}_2(\mathbb C)$ square to $I$

## Source and exact scope

In the MathOverflow problem *Conjugacy classes of involutions in Kac–Moody groups*, Mikhail Borovoi asks whether, for a simply connected complex Kac–Moody group $G$ associated with a generalized Cartan matrix, inclusion of the Cartan subgroup $H$ induces a bijection from $H_2/W$ to the $G$-conjugacy classes in $G_2$. Here $W$ is the Weyl group, $G_2=\{g\in G:g^2=1\}$ includes the identity, and $H_2=H\cap G_2$. If the bijection fails in general, the problem asks whether it holds for affine Kac–Moody groups. [MathOverflow problem](https://mathoverflow.net/questions/222682)

The Lean statement comes from the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement submitted by @Genbox).

The checked theorem says that a complex two-by-two matrix of determinant one that becomes the identity when squared must be the identity or its negative. This classification yields the requested bijection in the finite-type $A_1$ special case, where $G=\mathrm{SL}_2(\mathbb C)$ and $H$ is the diagonal torus.

**Theorem.** For every $a,b,c,d\in\mathbb C$ satisfying

$$
a^2+bc=1,\qquad b(a+d)=0,\qquad c(a+d)=0,\qquad
d^2+bc=1,\qquad ad-bc=1,
$$

either $(a,b,c,d)=(1,0,0,1)$ or $(a,b,c,d)=(-1,0,0,-1)$.

## Proof

Adding $a^2+bc=1$ and $ad-bc=1$ gives $a(a+d)=2$. If the trace $a+d$ were zero, this would give $0=2$ in $\mathbb C$, which Lean rules out with `norm_num`. Since $\mathbb C$ has no zero divisors, the equations $b(a+d)=0$ and $c(a+d)=0$ give $b=c=0$.

Subtracting $d^2+bc=1$ from $a^2+bc=1$ gives $a^2-d^2=0$, hence $(a-d)(a+d)=0$. The trace is nonzero, so $a=d$. With $b=0$, the equation $a^2+bc=1$ reduces to $a^2=1$. Factoring gives $(a-1)(a+1)=0$, so $a=1$ or $a=-1$. Together with $d=a$ and $b=c=0$, these are the two claimed tuples.

For the finite-type $A_1$ case, let $M$ have rows $(a,b)$ and $(c,d)$. The first four hypotheses are the entries of $M^2=I$, and the fifth says $\det M=1$. Both $I$ and $-I$ have determinant one, square to $I$, and belong to the diagonal torus. Thus $H_2=G_2=\{I,-I\}$. Both matrices are scalar, so conjugation by $G$ fixes each of them. The Weyl action on $H$ comes from conjugation by representatives in the normalizer of $H$, so it also fixes both matrices. The inclusion therefore takes the two singleton Weyl orbits bijectively to the two singleton conjugacy classes.

## Lean statements

- `OMA.S_mo_222682.main` states the coordinate theorem over $\mathbb C$, with the four equations for squaring to the identity and the determinant-one equation as hypotheses. [Lean statement](statement.lean)
- `OMA.solution` proves that exact statement. The proof file credits @Toolbloxindex. [Lean proof](proof.lean)
