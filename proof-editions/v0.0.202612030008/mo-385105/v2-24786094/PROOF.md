# Transverse intersection with a complementary projective subspace

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/385105) (2021).

**Theorem.** Let $X\subset\mathbb P^n$ be a Zariski-closed subset of dimension $r$ over an algebraically closed field. There is a projective linear subspace $L$ of dimension $n-r$ that meets $X$ in finitely many points. At each point $x$ of the intersection, the embedded projective tangent space of the reduced closed set $X$ meets $L$ only at $x$.

## Proof

We prove a version that also avoids a specified closed subset $Z\subset\mathbb P^n$ of dimension less than $r$. We allow $\dim X\le r$. When $n=r$, choose any point outside $Z$ as $L$. Its intersection with $X$ is empty or a single point, and the tangent condition is then automatic.

For $n>r$, each irreducible component $C$ of $X$ has a smooth point outside the other components. This uses that the ground field is perfect and that the closed subset is given its reduced structure. The embedded tangent space of $X$ at such a point has dimension $\dim C\le r$ and is a proper projective subspace. Choose a projection center $c$ outside $X\cup Z$ and outside one such tangent space for each component. This is possible because projective space is irreducible and the union of excluded proper closed sets is finite.

The set $B$ of points $x\in X$ for which $c\in T_xX$ is closed: it is cut out by evaluating the linearizations of all defining homogeneous polynomials at the fixed representative of $c$. The choice of $c$ makes $B$ omit a point of every component of $X$, so $\dim B<r$. Project from $c$ to $\mathbb P^{n-1}$. On $X$ and on $B\cup Z$ this is a morphism with closed image, by properness. Its fibers on $X$ lie on lines through $c$. Each such line meets $X$ in a proper closed subset, which is finite because $c\notin X$. Write $X'$ and $Z'$ for the images of $X$ and $B\cup Z$. Then $\dim X'\le r$ and $\dim Z'<r$.

By induction take an $(n-1-r)$-plane $L'$ in $\mathbb P^{n-1}$ meeting $X'$ finitely and transversely and avoiding $Z'$. Its inverse image under the linear quotient defining projection gives an $(n-r)$-plane $L$ through $c$. It avoids $Z$ and meets $X$ finitely by the finite fibers. At an intersection point $x$, let $x'$ be its image. Linearization of the homogeneous equations of $X'$ after pullback shows that any vector in the embedded tangent space at $x$ projects into the embedded tangent space at $x'$. Its image, if it also comes from $L$, lies on the line representing $x'$. Subtracting a multiple of a representative of $x$ then gives a vector in the projection kernel. The point $c$ is outside $T_xX$ because $x'$ avoids $Z'$, so this difference is zero. This proves transversality. Taking $Z$ empty gives the claim.

## Lean statements

- `OMA.S_mo_385105.main` states the finite complementary section and tangent-space equality over an algebraically closed field. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-385105/statement.lean).
- `OMA.solution` uses projection and induction while avoiding the tangent obstruction locus. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030008/results/mo-385105/proof.lean).
