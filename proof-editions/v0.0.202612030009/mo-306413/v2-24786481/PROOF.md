# Uncountably many square-equivalence classes of rational conic bundles

## Source and exact scope

[MathOverflow problem](https://mathoverflow.net/questions/306413) (2018).

**Theorem.** Over $\mathbb C$, for every $n\ge2$ there are uncountably many square-equivalence classes of rational conic bundles over $\mathbb P^n$. The bundles are presented by embeddings of the rational function field in $n$ variables into the rational function field in $n+1$ variables, with a generic conic. Square equivalence means an isomorphism of these embeddings allowing complex algebra automorphisms of both fields.

## Proof

### A rational family and a field test for equivalence

Use base coordinates $t,u,z_1,\ldots,z_{n-2}$ and set

$$
P_c(u)=(u-1)(u-4)(u-9)(u-c^2),\qquad
\Delta_c=P_c(u)-t^2/u,
$$

where $c\notin\{0,\pm1,\pm2,\pm3\}$. Take the generic conic $y^2=u x^2+\Delta_c$. With $r=t+ux$ the equation gives

$$
t-ux=\frac{u(P_c(u)-y^2)}{r}.
$$

Thus $u,z_1,\ldots,z_{n-2},y,r$ freely generate the total function field. The conic is nonsingular over the base because $u\Delta_c\ne0$.

A square equivalence from $c$ to $d$ transports the condition of having a point over each extension of the base field. To see the field-invariant condition, a smooth conic has a rational point over a field exactly when its function field is purely transcendental over that field. In the reverse direction a point over a rational function field in one variable specializes to a point over the field, using properness or clearing denominators and specializing away from the poles. The fields below are infinite. Thus isomorphic conic function fields give the same point tests after base change.

Put $F=\overline{\mathbb C(z_1,\ldots,z_{n-2})}$ and $E=F(u,w)$ with $w^2=uP_d(u)$. Embed the base into $E((\epsilon))$ by mapping $t$ to a formal square root of $w^2+\epsilon$ with constant term $w$. The conic for $d$ becomes $y^2=ux^2-\epsilon/u$. The element $u$ is a nonsquare in $E$, since the two quadratic extensions $F(u)(\sqrt u)$ and $F(u)(\sqrt{uP_d(u)})$ differ by the nonsquare $P_d(u)$, which has simple roots. There are no points at infinity over $E((\epsilon))$. On the affine chart $y^2-ux^2=-\epsilon/u$ is impossible, because the two square orders either differ or have leading terms that cannot cancel, so the left side has even order. After replacing $\epsilon$ by $\epsilon^2$ it has the point $x=\epsilon/u$, $y=0$. After adjoining a square root of $u$ to the coefficient field it also has a point, by factoring the difference of two squares. This coefficient extension is the field

$$
H_d=F(v)\bigl(\sqrt{P_d(v^2)}\bigr),\qquad v^2=u.
$$

For clarity, the Laurent-series extraction behind these tests is as follows. Write $a$ and $b$ for the transported coordinates $u$ and $t$, and $D=P_c(a)-b^2/a$. The first test implies that neither $a$ nor $P_c(a)$ is a square in $E((\epsilon))$. A square root of $a$ would split the conic. If $P_c(a)$ were a square, setting $x=b/a$ would give a point. If $a$ had positive order, $P_c(a)$ would have the nonzero square constant term $P_c(0)$ in $F$. If $a$ had negative order, $P_c(a)$ would have even order $4\operatorname{ord}(a)$ and square leading coefficient $a_0^4$. In both cases the leading term criterion for a square in a Laurent series field would give a square root. Hence $a$ has order zero, and its leading coefficient $a_0$ is nonsquare in $E$. It follows that $a_0$ is outside $F$.

If $D$ had even order, a point after ramification would give a solution to the original leading-coefficient equation over $E$: the valuation of $y^2-a x^2$ is the smaller of the two squared valuations, with no cancellation since $a_0$ is nonsquare. If the leading $y$ is nonzero, hold the leading $x$ fixed after scaling by the common order and solve for $y$ by a formal square root. If the leading $y$ is zero, the leading $x$ is nonzero and the same argument solves for $x$. Either lift gives a point before ramification. Thus the second test forces $D$ to have odd order. The third test with coefficients in $H_d$ now forces $a_0$ to become square there by the same no-cancellation argument. At order zero $P_c(a_0)$ is nonzero since $a_0$ is nonconstant over $F$. Positive order of $b$ would make $D$ have order zero, and negative order of $b$ would make $D$ have the even order of $b^2/a$. Thus $b$ has order zero, and the leading terms cancel to give $b_0^2/a_0=P_c(a_0)$. Writing $a_0=X^2$ in $H_d$ now gives the relation $Y^2=P_c(X^2)$ with $Y=b_0/X$ and $X$ nonconstant.

### The branch values bound each equivalence class

The equation $Y^2=P_c(X^2)$ yields an inclusion of function fields and hence a nonconstant map from the smooth projective curve for $H_d$ to the one for $H_c$. Both double covers have eight simple branch points and no branching at infinity, so both curves have genus three. By Riemann–Hurwitz the map has degree one. The archived proof obtains the same constraint directly from Laurent expansions of the pulled-back differentials $X^j\,dX/Y$, for $j=0,1,2$.

The ratio of the first two of these differentials recovers $X$. On the curve for $H_d$, all regular differentials have the form $Q(v)\,dv/\sqrt{P_d(v^2)}$ with $\deg Q\le2$. Thus $X$ is rational in $v$. Since both $X$ and $v$ give degree-two maps of the same curve to the line, $X$ is a fractional linear function of $v$. It carries the branch set $\{\pm1,\pm2,\pm3,\pm d\}$ to $\{\pm1,\pm2,\pm3,\pm c\}$. The three preimages of $1,-1,2$ determine that fractional linear function, and the preimage of $c$ determines $c$. All four preimages lie in a fixed eight-element set for a fixed $d$. Consequently each square-equivalence class contains only finitely many of the parameters. Since the parameter set is uncountable, so is the set of classes.

## Lean statements

- `OMA.S_mo_306413.main` defines the function-field equivalence and asserts uncountability for every dimension at least two. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-306413/statement.lean).
- `OMA.solution` constructs the family and bounds its equivalence classes. [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030009/results/mo-306413/proof.lean).
