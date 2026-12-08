### The resultant matrix and its cokernel

Assume $n\ge2$ and $d\ge2$. Put $m=n-1$, $P=\mathbb P^m_{\mathbb C}$, and let $Q$ be the quotient bundle in $\mathcal O_P(-1)\hookrightarrow\mathcal O_P^{m+1}\twoheadrightarrow Q$. Define the partition $\alpha_i=(m-i)(d-1)$ for $1\le i\le m$, and set
$$
\mathcal F=\mathbb S_\alpha Q(d-1),\qquad r=\operatorname{rank}\mathcal F.
$$
We use the following cohomology, with the twist written explicitly. For $\mathcal F(t)$, the shifted entries governing Bott's rule are
$$
(t+md,\ (m-1)d,\ (m-2)d,\ \ldots,\ d,\ 0).
$$
Indeed, up to a constant determinant line, dualizing the Schur representation of $Q$ replaces its partition by the reversed complement in the rectangle of width $\alpha_1$. This is again $\alpha$, and $\det Q\simeq\mathcal O_P(1)$ up to a constant line. Thus $\mathcal F(t)$ has the weights of $\mathbb S_\alpha Q^\vee(t+m(d-1))$, whose shifted entries are $t+m(d-1)+m$ and $\alpha_i+m-i$ for $1\le i\le m$. A repeated entry gives vanishing in all cohomological degrees. At $t=0$ the entries are decreasing, so only $H^0$ occurs. At $t=-nd$ the first entry must pass all $m$ others, so only $H^m$ occurs. Hence $\mathcal F(-jd)$ is acyclic for $1\le j\le m$. The Euler characteristic polynomial has leading coefficient $r/m!$ and these $m$ roots, so it is $\frac{r}{m!}\prod_{j=1}^m(t+jd)$. Both $h^0(\mathcal F)$ and $h^m(\mathcal F(-nd))$ are $r d^m$. [Eisenbud–Schreyer, Theorems 5.1 and 5.6, and the homogeneous construction following Theorem 5.6](https://arxiv.org/pdf/math/0111040v1#page=26)

Let $A$ be the polynomial ring in the coefficients of the universal $n$-tuple $u$. Write $V=\mathbb C^n$ for an auxiliary vector space indexing the forms. On $P_A$ let $K(u)$ be the Koszul complex twisted by $\mathcal F$, with its term in cohomological degree $-j$ given by
$$
\mathcal F(-jd)\otimes_{\mathbb C}\bigwedge^j V\otimes_{\mathbb C} A(-j).
$$
Here $A(-j)$ records the coefficient grading and the Koszul differentials have internal degree zero. Compute hypercohomology using the standard affine open cover of $P$ pulled back to $P_A$. The spectral sequence taking Čech cohomology first has terms $H^q(P,\mathcal F(-jd))\otimes\bigwedge^j V\otimes A(-j)$ at $(-j,q)$. Its only two nonzero terms are at $(-n,m)$ and $(0,0)$, of total degrees $-1$ and $0$. They give a single possible differential
$$
D(u)\colon H^m(P,\mathcal F(-nd))\otimes\bigwedge^n V\otimes A(-n)
       \longrightarrow H^0(P,\mathcal F)\otimes A .
$$
This square matrix has entries homogeneous of coefficient degree $n$. Under $u\mapsto f$, the map of Čech double complexes identifies the column cohomology of the specialized complex with the specialization of the two free groups. There are no earlier differentials. By naturality $D(f)$ is the differential for $K(f)$, and its cokernel is $\mathbb H^0(P,K(f))$. The quotient map from $H^0(P,\mathcal F)$ to this cokernel comes from including the last Koszul term as a subcomplex.

When $\operatorname{Res}(f)\ne 0$, the forms have no common projective zero, so the Koszul complex is locally contractible and $D(f)$ is invertible. Therefore $\det D$ is nonzero and its zero set is contained in the irreducible resultant hypersurface. Each irreducible factor of $\det D$ is consequently an associate of $\operatorname{Res}$. The determinant has degree $n r d^m$, whereas $\operatorname{Res}$ has degree $n d^m$. This proves $\det D=c\operatorname{Res}^{r}$ with $c\in\mathbb C^\times$. [Canino–Flavi–Galuppi–Luan, Theorem 2.1, Lemma 2.3 and Definition 2.4](https://arxiv.org/abs/2607.21422v2)

The Koszul complex $K(f)$ maps to $\mathcal F|_Z$ in degree zero since the image in its last term is $(f_1,\ldots,f_n)\mathcal F$ as a sheaf. This map, composed with the inclusion of $\mathcal F$, is restriction. Thus
$$
\operatorname{corank}D(f)\ \ge\
\dim_{\mathbb C}\operatorname{im}\bigl(H^0(P,\mathcal F)\longrightarrow H^0(Z,\mathcal F|_Z)\bigr).
\tag{1}
$$
The argument uses the complex even if its negative Koszul cohomology sheaves are nonzero.

### Restriction detects the scheme

The bundle $\mathcal F(-(d-1))=\mathbb S_\alpha Q$ is globally generated. Indeed, $Q$ is a quotient of a trivial bundle, and the induced map under a Schur functor is surjective, as one sees from local splittings. Choose $r$ global sections of $\mathbb S_\alpha Q$ giving a frame at one closed point in the closure of each associated point of $Z$. This is possible because each full-rank condition is a nonempty Zariski open condition on the space of $r$-tuples, and the list is finite. The determinant of the frame is nonzero at every associated point, since it is nonzero at the chosen point of its closure. Locally on $Z$ its determinant is therefore a nonzerodivisor. The adjugate shows that the resulting map $\mathcal O_Z^r\to(\mathbb S_\alpha Q)|_Z$ is injective. For $Z=\varnothing$ the desired estimate holds with $h_Z=0$.

Twisting this map by $\mathcal O_Z(d-1)$ gives an injection into $\mathcal F|_Z$. Products of the selected global sections with degree-$(d-1)$ forms are sections of $\mathcal F$ on $P$. Their restrictions to $Z$ span a copy of the direct sum of $r$ copies of $\operatorname{im}(R_{d-1}\to H^0(Z,\mathcal O_Z(d-1)))$. By (1),
$$
\operatorname{corank}D(f)\ge r h_Z(d-1).
$$
For any polynomial square matrix, the vanishing order of its determinant at $f$ is at least its corank there. After constant changes of bases, each row corresponding to the zero rows at $f$ has all entries in the maximal ideal at $f$. Expanding the determinant gives the order bound. Here $\det D=c\operatorname{Res}^{r}$, so division by $r$ proves the first inequality. A linear form avoiding the associated points of $Z$ is a nonzerodivisor on $\mathcal O_Z$. Multiplication by its $(d-2)$-nd power sends the image of $R_1$ injectively into the image of $R_{d-1}$. This proves the second inequality.

When $d=1$, the resultant is the ordinary determinant of the coefficient matrix. Its multiplicity is the corank, as is seen by reducing the matrix at $f$ to a block identity and zero block and perturbing the zero block by a scalar identity. The projective zero scheme is the projectivization of the kernel, with $h_Z(1)$ equal to the kernel dimension. For $n=1$ the sole form is $a x_1^d$, its resultant is $a$, and the projective zero scheme is empty for $a\ne0$ and $\mathbb P^0$ for $a=0$. This completes the proof of Theorem 1.

### The tensor pencil

Evaluation on repeated vectors turns $T$ and $t$ into homogeneous tuples $F$ and $G$. Take $f=F-\lambda_0G$. The coefficient of highest degree in $s$ in $\operatorname{Res}(f-sG)$ is nonzero because $\operatorname{Res}(G)\ne0$. Restricting a polynomial to this line cannot lower the vanishing order at $s=0$ below its multiplicity at $f$. The kernel of $R_1\to H^0(Z,\mathcal O_Z(1))$ is precisely the degree-one part of the saturated ideal defining $Z$. It cuts out the affine linear span in Definition 2.8, whose dimension is therefore $h_Z(1)$. This proves Corollary 2 for the original tensors and for any nonsingular direction.

For an illustration with embedded structure, let $n=q+2$ with $q\ge1$ and use coordinates $x,y,z_1,\ldots,z_q$. The quadratic tuple with entries $xz_i+z_i^2$ for $1\le i\le q$, followed by $(\sum_i z_i)^2$ and $0$, defines a projective scheme supported on the line $z_1=\cdots=z_q=0$. At $x=0$ this follows from $z_i^2=0$ on the support. At $x\ne0$, each $z_i$ is zero or $-x$, and the sum can vanish only if they are all zero. The line is generically reduced since $x+z_i$ is a unit near each of its points with $x\ne0$. At $[0:1:0:\cdots:0]$ the ideal on $y=1$ has generators in the square of the maximal ideal. Hence no nonzero linear form restricts to zero on the scheme: on this chart it would have to have zero constant and zero linear terms at that point. The scheme-theoretic span has dimension $n$, the reduced span has dimension $2$, and the component sum in Conjecture 1.5 is $4$. Taking the coordinate squares as pencil direction meets the nonsingularity hypothesis.
