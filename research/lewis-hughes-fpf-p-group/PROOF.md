Write $H_p(G)=\langle g\in G:g^p\ne1\rangle$. For a nilpotent associative algebra $A$, the group $G=1+A$ has law $(1+a)(1+b)=1+a+b+ab$. An action is algebra-induced when $1+a\mapsto 1+\sigma(a)$ for an $\mathbb F_p$-algebra automorphism $\sigma$.

### Proof of Theorem 1

Put $G=1+A$ and $H=\langle g\in G:g^p\ne1\rangle$. The binomial identity in characteristic $p$ gives $(1+a)^p=1+a^p$ in the unitization of $A$. Suppose $1<H<G$ and $[G:H]\ge p^2$. Since $H\ne1$, there is an $a_0$ with $a_0^p\ne0$. Put $n=\dim_{\mathbb F_p}A$ and $S=\{a\in A:a^p\ne0\}$. The bijection $a\mapsto1+a$ gives $|S|\le |H|\le p^{n-2}$ and $n\ge2$.

Choose a two-dimensional linear subspace $L$ of $A$ uniformly. Each nonzero vector belongs to $L$ with probability $(p^2-1)/(p^n-1)$, since the general linear group is transitive on nonzero vectors and each $L$ has $p^2-1$ of them. The expected number of points of $S\setminus\{a_0\}$ in $a_0+L$ is
$$
  \frac{(|S|-1)(p^2-1)}{p^n-1}\le
  \frac{(p^{n-2}-1)(p^2-1)}{p^n-1}<1.
$$
Thus some plane $a_0+L$ meets $S$ only in $a_0$. Choose a linear functional $\ell:A\to\mathbb F_p$ with $\ell(a_0^p)\ne0$ and a basis $u,v$ of $L$. The polynomial
$$
  f(s,t)=\ell\big((a_0+su+tv)^p\big)
$$
has total degree at most $p$ by multilinearity of multiplication. As a function on $\mathbb F_p^2$ it is supported at $(0,0)$, where it takes the value $b=\ell(a_0^p)\ne0$. Reduction by $s^p=s$ and $t^p=t$ never increases total degree. A polynomial of degree at most $p-1$ in each variable is uniquely determined by its values on the grid, by applying the univariate root bound in each variable. The reduced polynomial for these values is $b(1-s^{p-1})(1-t^{p-1})$, of degree $2(p-1)>p$. This contradiction proves the index assertion.

The polynomial support estimate is also a consequence of Alon and Füredi’s Theorem 5. For sharpness, take the free nonunital associative algebra on $x,y$ truncated above degree $p$. In its homogeneous component of degree $p$, quotient by the kernel of the linear functional that takes $y^p$ to $1$, $x^{p-1}y$ to $-1$, and every other word to zero. This kernel is an ideal because the top component annihilates the entire nonunital algebra on both sides. Write $z$ for the nonzero image of $y^p$. If the linear part of $a$ is $sx+ty$, its power is
$$
 a^p=(t^p-s^{p-1}t)z=t(1-s^{p-1})z.
$$
The coefficient of $x$ is a surjective group homomorphism $1+A\to(\mathbb F_p,+)$ because products contribute only in degree at least two. The elements with nontrivial $p$-th powers lie in its kernel and are exactly those with $t\ne0$ in that kernel. Any element there with $t=0$ is the quotient of two with $t=1$, by multiplying it on the right by $1+y$. Thus the kernel equals the Hughes subgroup and has index $p$.

For the assertion over an extension field $K$, suppose there is $a_0$ with $a_0^p\ne0$. Choose a $K$-linear functional $\ell$ with $\ell(a_0^p)\ne0$. Partition $A$ into the affine lines parallel to $K a_0$. On each such line, $t\mapsto\ell((v+ta_0)^p)$ has degree $p$ with leading coefficient $\ell(a_0^p)$. It has at most $p$ roots. On the line through zero it has exactly one root. Hence the number of elements with nonzero $p$-th powers exceeds $|A|(1-p/|K|)$, which is at least $|A|/p$ because $|K|\ge p^2$. A proper subgroup of $1+A$ has order at most $|A|/p$, so the Hughes subgroup is all of $1+A$.

### Proof of Theorem 2

Let $G$ be any finite $p$-group with fixed-point-free $\alpha$ of exact order $q$. The nonidentity elements come in orbits of size $q$, so $q\mid |G|-1$ and $q\ne p$. If $N$ is an $\alpha$-invariant normal subgroup, an $\alpha$-fixed coset in $G/N$ has $|N|$ elements. This size is coprime to $q$, so the coset contains a fixed representative and equals $N$. In particular the action on the Hughes quotient is fixed-point-free. For odd $p$, Theorem 1 shows that a nontrivial proper Hughes subgroup in an algebra group forces $q\mid p-1$, by counting orbits in the quotient of order $p$.

The characteristic-two case was established by Lewis and Sracic in §4 using a result of Hughes. For $p=2$, the proper nontrivial Hughes subgroup in any finite 2-group has index two. To see this, every outside element is an involution and inverts $H$, because its products with elements of $H$ are also outside involutions. If the product of two outside elements were outside, it would both centralize and invert $H$, and every element of $G$ would square to one. This contradicts $H\ne1$. Hence all outside elements lie in one coset and the index is two. The fixed-point-free action on the quotient rules out that index.

It remains to consider odd $p$ with $q\mid p-1$ and an algebra-induced action. The algebra automorphism $\sigma$ has no nonzero fixed vector, since a fixed vector would give a fixed group element. It diagonalizes over $\mathbb F_p$, where $X^q-1$ has distinct roots. Write $A=\bigoplus_{i\in\mathbb Z/q\mathbb Z}A_i$ for the eigenspace grading indexed by powers of a primitive $q$-th root. Then $A_0=0$ and $A_iA_j\subseteq A_{i+j}$. The following prefix argument is the cyclic case of Bergman and Isaacs’s Lemma 1.1. In a word of $q$ homogeneous factors, the $q+1$ prefix sums of their grades, including the empty sum, contain a repetition. The intervening nonempty consecutive product lies in $A_0$ and is zero. Associativity and linearity now give $A^q=0$. Since $q<p$, each $a^p=0$ and every element of $G$ is killed by $p$. In all cases where $H=1$, the action of exact order $q$ implies $G\ne1$, so its exponent is exactly $p$.

### A class-five example with an automorphism of order eleven

Take $K=\mathbb F_{5^5}$ and choose $\zeta\in K^\times$ of order eleven. Start with the free nonunital associative $K$-algebra on $x,y$ truncated above degree five. For $0\le i\le5$, let $S_i$ be the sum of all length-five words with $i$ copies of $x$. Quotient the algebra by the span of the $S_i$. This is an ideal in top degree. For every $a$ whose linear part is $sx+ty$, its fifth power is the image of $\sum_i s^i t^{5-i} S_i$, hence zero. Scaling a homogeneous element of degree $j$ by $\zeta^j$ defines an algebra automorphism of exact order eleven with zero fixed subspace. The multiplicative order of $5$ modulo eleven is five, so $K^\times$ contains the required root.

Use the Lie bracket $[a,b]=ab-ba$ in the truncated algebra. In $[[[y,x],x],[y,x]]$, the coefficients of $xxxyy$ and $xxyyx$ are respectively zero and one: the first comes from neither of the products $(yx^2-2xyx+x^2y)(yx-xy)$ and $(yx-xy)(yx^2-2xyx+x^2y)$, and the second comes from the term $(x^2y)(yx)$ in the first product. They would be equal in any element of the span of the $S_i$. Thus this weight-five bracket survives the quotient. A group commutator of $1+a$ and $1+b$, formed as $g^{-1}h^{-1}gh$, has leading term $[a,b]$ modulo degree greater than the sum of the leading degrees of $a,b$, since $g^{-1}h^{-1}gh-1=g^{-1}h^{-1}(ab-ba)$ and $g^{-1}h^{-1}$ has constant term one. Put $c=[1+y,1+x]$ and $d=[c,1+x]$. Then $[d,c]$ gives a nontrivial element of $\gamma_5(1+A)$ and of $(1+A)''$. Commutators increase degree, so $\gamma_6(1+A)=1$. This is an exponent-five, nonmetabelian example of class five in the range of Theorem 2.
