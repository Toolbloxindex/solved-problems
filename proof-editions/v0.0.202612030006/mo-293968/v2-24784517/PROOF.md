# A counterexample to vanishing of an étale sheaf tensor in local dimension at least two

## Source and exact scope

[The MathOverflow problem (2018)](https://mathoverflow.net/questions/293968) asks whether $j_*A\otimes_{\mathbb Z}i_*B$ vanishes for a closed immersion $i:Z\hookrightarrow X$ of codimension at least two and its open complement $j:U\hookrightarrow X$. The audited statement expresses the dimension condition as $\dim\mathcal O_{X,i(z)}\ge2$ for every $z\in Z$. It uses sheaves of abelian groups on the small étale sites, direct-image presheaves defined by base change, and the sheafification of their pointwise tensor product.

**Counterexample.** There exist a closed immersion $i:Z\hookrightarrow X$ with $\dim\mathcal O_{X,i(z)}\ge2$ at every $z\in Z$ and étale sheaves $A$ on $U$ and $B$ on $Z$ such that the sheafification of $j_*A\otimes_{\mathbb Z}i_*B$ is nonzero.

## Proof

Take $R=\mathbb Q[[x]][[y]]$, $X=\operatorname{Spec}R$, and let $Z$ be the spectrum of its residue field, embedded by the quotient map. The ring is a local domain, and the inclusion chain
$$
(0)\subsetneq \ker(R\to\mathbb Q[[x]])\subsetneq (x,y),
$$
where the map is outer constant coefficient, proves the dimension bound. The first inclusion is strict because the kernel contains $y\ne0$. The kernel is prime because $\mathbb Q[[x]]$ is a domain, and it omits the nonunit $x$, so the second inclusion is strict. The local ring at the unique image point of $Z$ is $R$. The generic point of $X$ lies in $U$ since $(0)$ is distinct from the maximal ideal. Hence $U$ is dense.

For a scheme $W$ use the sheaf on its small étale site whose sections over $T\to W$ are all set maps from the points of $T$ to $\mathbb Z$. Restrictions are precomposition with the point maps. To check the sheaf property, a jointly surjective étale covering gives at least one lift of each point. Any two lifts of a common point are compared by a point of the fiber product: the two residue fields are extensions of a common field, whose tensor product is nonzero because the factors are nonzero vector spaces over that field. A prime of this tensor product gives the needed point. Thus compatible local functions assign the same value to every lift of a point and descend uniquely; the addition is pointwise. Use this sheaf for $A$ on $U$ and $B$ on $Z$.

Over the identity étale object $X\to X$ form the tensor of the constant-one section on $U$ with the constant-one section on $Z$. If its image were zero in the sheafified tensor, it would restrict to zero in the presheaf on a covering sieve. Pick a member $T\to X$ of that sieve with a point over the image of $Z$. The same residue-field argument gives a point of $T\times_X Z$. The image of $T$ in $X$ is nonempty and open because étale morphisms are open. It meets the dense open $U$, so $T\times_X U$ also has a point.

In the tensor presheaf over $T$, evaluation at one point of each of these base changes sends the restricted section to $1\otimes1$, which is nonzero in $\mathbb Z\otimes_{\mathbb Z}\mathbb Z$ by multiplication. Thus it cannot vanish on this sieve member. Its image in the sheafification is nonzero, proving the claim.

## Lean statements

`OMA.S_mo_293968.main` states vanishing under the local-dimension bound. `supportPointFunctions_isSheaf` proves the gluing property, `support_stalk_dim` gives the local-dimension bound, and `supportTensor_nonzero` verifies nonvanishing. `OMA.disproof` combines these for the nested power series ring over the rationals. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-293968/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-293968/proof.lean)
