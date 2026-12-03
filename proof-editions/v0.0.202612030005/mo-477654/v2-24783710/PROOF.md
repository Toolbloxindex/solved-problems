# The field degree divides the order of the first unit cohomology group for imaginary abelian number fields

## Source and exact scope

A. Maarefparvar posed the problem on [MathOverflow in 2024](https://mathoverflow.net/questions/477654). An imaginary abelian number field is a totally complex finite abelian Galois extension of $\mathbb Q$. Its Galois group acts on the units of its ring of integers by field automorphisms.

**Theorem.** For every such field $K$, with $G=\operatorname{Gal}(K/\mathbb Q)$ and $U=\mathcal O_K^\times$, the group $H^1(G,U)$ is finite and its order is divisible by $[K:\mathbb Q]$.

## Proof

Choose an embedding of $K$ in $\mathbb C$ and let $c\in G$ induce complex conjugation. Index the embeddings by $h\in G$. Form the additive group $L$ of pairs $(u,z)$ with $u\in U$, $\exp z_h=h(u)$ and $z_{ch}=\overline{z_h}$. The group operation multiplies units and adds logarithms. An element $g$ acts on the unit by $g$ and on the logarithms by $z_h\mapsto z_{hg}$. Projection to $U$ is onto, since the embeddings occur in distinct conjugate pairs and one can choose a logarithm on one member and conjugate it on the other. The kernel consists of opposite integer multiples of $2\pi i$ on those pairs. Dirichlet's unit theorem gives finite generation of $U$, hence of $L$. The logarithms determine the unit, so $L$ is torsion-free and therefore free of finite rank. If a pair is fixed by $G$, its unit is a rational unit and its logarithms are constant and real. The exponential is positive, so the unit is $1$ and the logarithms are zero.

The projection induces an injection $H^1(G,L)\to H^1(G,U)$. Indeed, take a cocycle whose unit component is a coboundary $g(u)/u$. The logarithm component is a cocycle in the real vector space of conjugate-symmetric families. Averaging over $G$ writes it as $gz-z$ for a conjugate-symmetric family $z$: take $z$ to be minus the average of the cocycle values. The equations for the exponential imply that $\exp z_h/h(u)$ is constant as $h$ varies. By conjugation it is real and nonzero. Subtract the real logarithm of its absolute value from all the $z_h$, and replace $u$ by $-u$ if the ratio was negative. The resulting pair belongs to $L$ and has the original cocycle as its coboundary.

Consider an integer group ring element $\sum_h a_h h$ acting as zero on $L$. Testing the logarithm families of opposite periods and reading the coordinate of the chosen embedding gives $a_h=a_{ch}$ for every pair. The real parts of the logarithms of units, with one entry per conjugate pair, span the real hyperplane of coordinate sum zero by Dirichlet's unit theorem. Testing these logarithms gives that all pair coefficients are equal. Hence the augmentation $\sum_h a_h$ of any annihilator of $L$ is divisible by $|G|$.

We now use the coboundary map $d:L\to \operatorname{Map}(G,L)$, $d(x)(g)=gx-x$. It is injective because there are no fixed elements. Smith normal form gives a basis $(b_i)$ of $L$ and members $(v_i)$ of a basis of the target with $d(b_i)=s_i v_i$, $s_i\ne0$. Each $v_i$ is a cocycle because its nonzero multiple is a cocycle and the cocycle equations have values in the torsion-free group $L$. Their classes therefore generate a subgroup of order $\prod_i|s_i|$ in $H^1(G,L)$.

To see divisibility of this product, let $\ell_i$ be the coordinate functionals on $L$ for $(b_i)$ and $\phi_j$ the target coordinate for $v_j$. Write $q_{jg}(x)$ for $\phi_j$ on the function supported at $g$ with value $x$ there. Then
$$
s_j\ell_j(x)=\phi_j(d(x))=\sum_{g,i}q_{jg}(b_i)\ell_i((g-1)x).
$$
On the dual module use the action $(g\ell)(x)=\ell(gx)$, which is an action since $G$ is abelian. The identity gives the relations $\sum_i B_{ij}\ell_i=0$ over $\mathbb Z[G]$, with $B_{ij}=s_j\delta_{ij}-\sum_g q_{jg}(b_i)(g-1)$. Applying the adjugate shows that $\det B$ kills all coordinate functionals. Evaluation then shows it kills $L$, since these functionals separate points. Its augmentation is $\prod_i s_i$, by applying augmentation to the matrix, which becomes diagonal. Thus $|G|$ divides $\prod_i |s_i|$.

Finally, $H^1(G,U)$ is finitely generated since it is a subquotient of a finite product of the finitely generated group $U$. Summing the cocycle identity over $G$ shows that multiplication by $|G|$ on a cocycle is a coboundary, so the cohomology group is finite. The subgroup computed in $H^1(G,L)$ injects into it. Its order is divisible by $|G|=[K:\mathbb Q]$, proving the result.

## Lean statements

The audited declaration is [`OMA.S_mo_477654.main`](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-477654/statement.lean). The checked proof combines `oma477654_log_h1_injection`, `oma477654_log_annihilator` and `oma477654_smith_index` in [`OMA.solution`](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030013/results/mo-477654/proof.lean).
