# The canonical embedding of a real Banach lattice extends to an order embedding of its bidual into an ultrapower

## Source and exact scope

The 2022 MathOverflow problem asks for an extension of the constant-family embedding of a real Banach lattice $E$ into one of its ultrapowers that respects the bidual order. Here the norm of the ultrapower class $[x_i]$ is $\lim_{\mathcal U}\|x_i\|$, and $[x_i]\le[y_i]$ means that the norm of $(x_i-y_i)^+=(x_i-y_i)\vee0$ tends to zero along $\mathcal U$ for representatives of the classes. The order on $E^{**}$ is tested against all positive continuous linear functionals on $E$. [MathOverflow 431661](https://mathoverflow.net/questions/431661)

**Theorem.** For every real Banach lattice $E$ there is an index set $I$, an ultrafilter $\mathcal U$ on $I$ containing no singleton, and a linear map $J:E^{**}\to E_{\mathcal U}$ that extends the constant-family embedding along the canonical map $E\to E^{**}$. There exist $c,C>0$ with $c\|\xi\|\le\|J\xi\|\le C\|\xi\|$ for every $\xi$, and
$$
J\xi\le J\eta\quad\Longleftrightarrow\quad
\xi(\phi)\le\eta(\phi)\ \text{for every positive }\phi\in E^*.
$$
The checked construction realizes the norm bounds with $c=C=1$.

## Proof

### Norm-bounded positive coordinates

For $\xi\in E^{**}$ let $K_\xi$ consist of the $x\in E$ of norm at most $\|\xi\|$, with the additional condition $x\ge0$ if $\xi$ is positive. Each $K_\xi$ is convex and contains zero. We first prove
$$
\phi(x)\le r\text{ for all }x\in K_\xi \quad\Longrightarrow\quad \xi(\phi)\le r. \tag{1}
$$
This is immediate for $\xi=0$ since $r\ge0$. Otherwise scale each allowed nonzero $x$ to norm $\|\xi\|$. The assumption gives $\phi(x)\le d\|x\|$ where $d=r/\|\xi\|$, for all $x$ if $\xi$ is not positive, and for all $x\ge0$ if it is. In the first case, applying the bound to $x$ and $-x$ gives $\|\phi\|\le d$, proving (1).

In the positive case we construct $\psi\ge0$ with $\psi-\phi\ge0$ and $\|\psi\|\le d$. On the diagonal of $E\times E$, the linear map $(x,x)\mapsto\phi(x)$ is bounded above by the sublinear function
$$
P(u,v)=d\|u^+\|+\|\phi\|\|(-v)^+\|.
$$
The bound follows by decomposing $x=x^+-(-x)^+$, and sublinearity follows from positive homogeneity and $(x+y)^+\le x^++y^+$ together with solidity of the norm. Hahn–Banach extends the diagonal map to a linear $g\le P$. Put $\psi(x)=g(x,0)$. Applying the bound to $(x,0)$ and $(-x,0)$ gives $|\psi(x)|\le d\|x\|$. If $x\ge0$, then $g(-x,0)\le0$ and $g(0,x)\le0$, proving $\psi(x)\ge0$ and $\psi(x)\ge\phi(x)$ respectively. Thus $\xi(\phi)\le\xi(\psi)\le\|\xi\|\|\psi\|\le r$, proving (1).

### Simultaneous approximation

An assignment $f$ chooses $f(\xi)\in K_\xi$ for every $\xi\in E^{**}$. Let $G$ be a real normed space, and take a finite set $F$ of bidual vectors and continuous linear maps $A_\xi:E\to G$. Suppose $b\in G$ satisfies
$$
\psi(b)=\sum_{\xi\in F}\xi(\psi\circ A_\xi)\qquad(\psi\in G^*).
$$
Then $b$ belongs to the norm closure of the values $\sum_{\xi\in F}A_\xi f(\xi)$. Indeed, these values form a convex set. If $b$ were outside its closure, geometric Hahn–Banach would give a $\psi$ bounded above on it by $r<\psi(b)$. By (1), for each $\xi$ we can choose an allowed coordinate with $\psi(A_\xi f(\xi))>\xi(\psi\circ A_\xi)-\epsilon$. Choose $\epsilon$ so that $|F|\epsilon<\psi(b)-r$. Summing contradicts the separating bound.

Use tests having values in $E\times\mathbb R$. In the $E$ component ask that $f(\xi+\eta)-f(\xi)-f(\eta)$ and $f(a\xi)-af(\xi)$ approximate zero, and that $f(\widehat x)$ approximate $x$, where $\widehat x(\phi)=\phi(x)$. In the real component ask that $\phi(f(\xi))$ approximate $\xi(\phi)$. The compatibility identity for each test is exactly the corresponding identity in the bidual, or the definition of $\widehat x$. A finite set of tests is one test into the product of its target spaces, equipped with the maximum norm. Every continuous linear functional on this finite product decomposes as the sum of its restrictions to the coordinates, so the compatibility identity holds for the product. The closure result gives an assignment approximating each test within any positive tolerance.

### The ultrapower

Index the assignments by pairs $(S,n)$ with $S$ a finite set of tests and $n\in\mathbb N$, ordered by inclusion and increasing $n$. Choose at each index an assignment approximating the tests in $S$ within $1/(n+1)$. The sets of indices beyond a given index have the finite intersection property, so choose an ultrafilter containing them. It contains no singleton since the second coordinate can always be required to increase beyond the value of that singleton.

Put $J\xi=[f_i(\xi)]$. The family is bounded by $\|\xi\|$. For each fixed test, its error tends to zero along the ultrafilter because it is eventually included and the tolerance tends to zero. The first three tests give linearity and the diagonal identity. Adding or scaling norm-null errors leaves them norm-null, so these assertions hold for arbitrary representatives. In particular every $\phi\in E^*$ satisfies $\lim_{\mathcal U}\phi(f_i(\xi))=\xi(\phi)$. The norms have an ultrafilter limit $r$ in the compact interval $[0,\|\xi\|]$. Taking limits in $|\phi(f_i(\xi))|\le\|\phi\|\|f_i(\xi)\|$ gives $|\xi(\phi)|\le\|\phi\|r$. Taking the supremum over the dual unit ball yields $r=\|\xi\|$.

If $\xi\le\eta$, then every $f_i(\eta-\xi)$ is positive. The additivity test shows that $f_i(\eta)-f_i(\xi)$ differs from this positive family by a norm-null family. The positive-part operation is norm-nonexpansive in a Banach lattice, so $(f_i(\xi)-f_i(\eta))^+$ is norm-null. Conversely, if $J\xi\le J\eta$, choose representatives $x_i,y_i$ with $(x_i-y_i)^+$ norm-null. A positive functional satisfies $\phi(x_i-y_i)\le\|\phi\|\|(x_i-y_i)^+\|$. Its limits on any representatives are $\xi(\phi),\eta(\phi)$, since norm-null differences have evaluation tending to zero. Taking the limit gives $\xi(\phi)\le\eta(\phi)$. This proves the equivalence of the two orders.

## Lean statements

`OMA.S_mo_431661.main` states the ultrapower extension with its norm and order conditions. In `S65Local`, `exists_positive_majorant` and `support_bound` prove (1), `finite_batch_closure` and `approx_tests` give simultaneous approximation, and `embedding_from_coordinates` establishes the norm and order assertions. `OMA.solution` gives the required map. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-431661/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-431661/proof.lean)
