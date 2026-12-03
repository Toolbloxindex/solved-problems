# A counterexample to functorial choices of equivariant extensions

## Source and exact scope

The [2015 MathOverflow problem](https://mathoverflow.net/questions/220468) asks for extension operators on spaces of equivariant maps that compose along compact Lie subgroup inclusions. The checked category uses compact Hausdorff real Lie groups with carriers in a fixed set-theoretic universe. Its arrows are literal inclusions of underlying sets that respect multiplication and are topological embeddings. Each group contains the same compact Lie group $K$, acting by left translation. The map spaces consist of continuous equivariant maps to a continuous $K$-space $Y$, with the compact-open subspace topology. The proposed operators are continuous, restrict to the given map, are identities on identity inclusions and compose along chains of inclusions. The fixed space $Y^L$ is assumed contractible for every proper closed subgroup of $K$, with $Y^K$ empty.

**Counterexample.** There are $K,Y$ satisfying those conditions for which no family of extension operators has the stated properties.

## Proof

Take $K=\{1,-1\}$ and $Y=\mathbb R^{\mathbb N}\setminus\{0\}$ in the product topology, with $-1$ acting by coordinatewise negation. There are no $K$-fixed points. The only proper closed subgroup is trivial, with fixed space $Y$. To contract $Y$, first interpolate from the identity to the shift $S(y)=(0,y_0,y_1,\ldots)$. This homotopy stays nonzero: a zero at an intermediate time would make a nonzero sequence an eigenvector of the shift, which is impossible by inspecting the first nonzero coordinate. The shift is injective, so the endpoint is nonzero too. Then interpolate from $S(y)$ to $e_0=(1,0,\ldots)$, staying nonzero by the zeroth coordinate at each positive time. All coordinate formulas are continuous, giving a contraction. The sign action is continuous since $K$ is discrete.

On the set of circle points let $p$ be the involution fixing the fourth roots of unity and sending every other point to its multiplicative inverse. Take $G_0$ to be the ordinary circle group, and $G_1$ to be the group on the same carrier with law, topology and smooth structure transported by $p$. That is, $p:G_1\to G_0$ is an isomorphism of Lie groups by construction. The fourth roots form a common finite subgroup with the same multiplication and discrete subspace topology. For each integer $n\ge0$, the roots of order dividing $2(4n+1)$ form another common subgroup: their intersection with the fourth roots is exactly $\{1,-1\}$, on which inversion agrees with the identity. Thus throughout this subgroup $p$ acts as inversion, which is an automorphism there, so transporting the group law leaves its restriction unchanged. In each of these finite subgroups and both circles, the inclusion of $K$ is literal.

Take the equivariant map $f:K\to Y$ given by $f(1)=e_0$, $f(-1)=-e_0$. If functorial extensions existed, extend $f$ to both circles and express the two maps as $F_0,F_1$ in ordinary circle coordinates, using $p$ on the second domain. Factoring either extension through a common subgroup $H$ and restricting to $H$ gives precisely its extension of $f$. Therefore
$$
F_0(z)=F_1(p(z))
$$
for every $z$ in a common subgroup. At $z=i$ this says $F_0(i)=F_1(i)$. Take $z_n=\exp(2\pi i n/(4n+1))$. It belongs to the subgroup of order $2(4n+1)$, where $p(z_n)=z_n^{-1}$, and tends to $i$. The equality above, continuity of both maps and Hausdorffness of $Y$ give $F_0(i)=F_1(-i)$. In the ordinary circle coordinates of $G_1$ left multiplication by the nonidentity in $K$ sends $i$ to $-i$ because $p(-1)=-1$. Equivariance would now give $F_1(i)=F_1(-i)=-F_1(i)$, contradicting $F_1(i)\in Y$. This rules out the family.

## Lean statements

`OMA.S_mo_220468.main` states the existence of the continuous, composable extension operators for all allowed $K$ and $Y$. `OMA.disproof` proves its negation. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-220468/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-220468/proof.lean)
