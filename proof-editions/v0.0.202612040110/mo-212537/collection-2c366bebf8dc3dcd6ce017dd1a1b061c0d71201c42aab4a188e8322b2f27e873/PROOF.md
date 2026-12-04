# A counterexample to monoid algebra catenarity over the universally catenary field $\mathbb Q$ for a cancellative torsion-free commutative monoid of rank three

## Source and exact scope

Fred Rohrer's MathOverflow problem asks for conditions on a commutative monoid $M$ that ensure $R[M]$ is catenary when $R$ is a universally catenary commutative ring. Rohrer lists positive results for finitely generated monoids, cancellative torsion-free monoids of rank one, and torsion-free groups of finite rank. [MathOverflow problem](https://mathoverflow.net/questions/212537)

The upstream Lean repository at commit `7513dc620b7c12c4237e7809dc2369311ee17733` formalizes the assertion that cancellativity, torsion-freeness and finite rank together suffice (statement credited to @deepqntm). It represents these monoids additively as submonoids of $\mathbb Q^r$ for some nonnegative integer $r$. The rank is the dimension over $\mathbb Q$ of the rationalization of the group of differences. A cancellative torsion-free monoid of finite rank embeds in that rationalization, and any submonoid of $\mathbb Q^r$ has rank at most $r$.

A ring is catenary if for each pair of comparable prime ideals, every inclusion-maximal chain in their closed interval has the same finite cardinality. Both endpoints count as elements, so the number of strict inclusions in a finite maximal chain is one less than its cardinality. A commutative ring is universally catenary here if it is Noetherian and every finitely generated commutative algebra over it is catenary. For an additive monoid $M$, the monoid algebra $R[M]$ consists of finite sums of monomials $X^a$ with coefficients in $R$ and exponents $a\in M$, multiplied by the rule $X^aX^b=X^{a+b}$.

Even over the universally catenary field of rational numbers, the algebra of a cancellative torsion-free commutative monoid of rank three can have two maximal prime chains between the same endpoints with different numbers of elements. The counterexample is a supporting result for Rohrer's problem about sufficient conditions.

**Counterexample.** Let $R=\mathbb Q$, which is universally catenary, and define the additive monoid $M$ by

$$
M=\{(x,y,z)\in\mathbb Q^3 : x+\sqrt{2}\,y\ge 0,\ z\ge 0,\ x+z\ge 0\}.
$$

The monoid $M$ is cancellative, torsion-free and commutative of rank three, and $R[M]$ is not catenary. This refutes the assertion that for every universally catenary commutative ring $R$, every $r\in\mathbb N$, and every additive submonoid $N\subseteq\mathbb Q^r$, the algebra $R[N]$ is catenary. The quantifiers over rings and algebras in Lean range over its lowest type universe.

## Proof

### Prime ideals from nonnegative weights

Let $k$ be a field and $N$ a commutative additive monoid such that $k[N]$ is a domain. For an additive map $u:N\to\mathbb R$ with $u\ge 0$, let $C_u$ be the $k$-linear map on $k[N]$ that keeps the monomials of weight zero and sends the others to zero. This preserves $1=X^0$ and multiplication because $u(a+b)=0$ holds exactly when $u(a)=u(b)=0$. Consequently $P_u=\ker C_u$ is prime, as the inverse image of the zero ideal of a domain. A polynomial belongs to $P_u$ exactly when all its coefficients at exponents of weight zero vanish. In particular $X^a\in P_u$ if and only if $u(a)>0$.

For two such weights $u,v$, if $v(b)=0$ implies $u(b)=0$ for all $b$, then $P_u\subseteq P_v$. This inclusion is strict if there is an $a$ with $u(a)=0$ and $v(a)>0$, by testing $X^a$.

Suppose $N$ is cancellative and $P_u\subseteq P_v$. Assume that for each $a\in N$ with $u(a)=0$ there is $t\in N$ with $v(t)=0$ such that for every $b\in N$ with $u(b)=0$ and $v(b)\ge v(a)$, there is $d\in N$ with $u(d)=0$ and $a+d=b+t$. We show that every prime $P$ with $P_u\subseteq P\subseteq P_v$ equals one of the endpoints.

If $P\ne P_u$, choose $f\in P\setminus P_u$. Then $g=C_u(f)$ is nonzero and belongs to $P$, since $f-g\in P_u$. Choose an exponent $a$ of least $v$-weight in the finite support of $g$. Every exponent $b$ in that support has $u(b)=0$. Apply the shift condition at $a$ to choose $t$ and, for each such $b$, an exponent $d_b$ with $a+d_b=b+t$. If $g_b$ denotes the coefficient of $X^b$, put $h=\sum_b g_b X^{d_b}$ over that support. The shift identities give $X^a h=X^t g\in P$. The exponents $d_b$ are distinct by cancellation of $t$ in $b+t$. Also $v(d_a)=0$ by applying $v$ to $a+d_a=a+t$. Thus $h$ has a nonzero coefficient at the weight-zero exponent $d_a$, so $h\notin P_v$ and hence $h\notin P$. Primality gives $X^a\in P$.

To prove $P_v\subseteq P$, take an exponent $b$ in the support of any polynomial in $P_v$. If $u(b)>0$, then $X^b\in P_u\subseteq P$. Otherwise $u(b)=0$, and $v(b)>0$ by the membership criterion for $P_v$. Choose a natural number $n>v(a)/v(b)$ by the Archimedean property of the reals. The shift at $a$ applies to $nb$ and gives $a+d=nb+t$ with the same $t$. Hence $(X^b)^n X^t=X^a X^d\in P$. Since $v(t)=0$, the monomial $X^t$ lies outside $P_v$ and therefore outside $P$. Primality first puts $(X^b)^n$ in $P$ and then $X^b$ in $P$. Every polynomial of $P_v$ is a sum of scalar multiples of these monomials, so it belongs to $P$.

### Two chains for the monoid in the counterexample

On $\mathbb Q^3$ define the real weights

$$
w(x,y,z)=x+\sqrt{2}\,y,\qquad Z(x,y,z)=z,\qquad L(x,y,z)=x+z.
$$

The three defining inequalities for $M$ are preserved under addition and hold at zero, so $M$ is an additive submonoid of $\mathbb Q^3$. It inherits commutativity, cancellation and torsion-freeness from the additive group $\mathbb Q^3$. The coordinate unit vectors $a_X=(1,0,0)$, $a_Y=(0,1,0)$ and $a_Z=(0,0,1)$ belong to $M$, as verified below. The group of differences embeds in $\mathbb Q^3$ and contains these three independent vectors, so it has rank three.

For any field $k$, the monoid algebra $k[M]$ embeds in the algebra of the additive group $\mathbb Q^3$ by sending each basis monomial to the monomial with the same exponent. The group is ordered lexicographically, with order preserved by translation. In a product of two nonzero finite sums, the sum of their largest exponents occurs only from the two largest terms, so its coefficient is nonzero. This is the ordered monoid algebra domain result used in Lean. The embedding therefore makes $k[M]$ a domain.

The weights $w,Z,L$ and their sums are nonnegative on $M$. By irrationality of $\sqrt{2}$, a rational triple with $w=0$ has $x=y=0$, since $y\ne 0$ would give $\sqrt{2}=-x/y$. Thus the zero set of $w$ in $M$ is the nonnegative rational vertical axis, and the zero set of $w+Z$ is just the origin. Also $Z+L=0$ forces $Z=0$.

We obtain the two chains

$$
P_0\subsetneq P_w\subsetneq P_{w+Z},
\qquad
P_0\subsetneq P_Z\subsetneq P_{Z+L}\subsetneq P_{w+Z},
$$

where $P_0=(0)$ is defined by the identically zero weight. For each indicated inclusion the zero set of the weight on the right is contained in the zero set of the weight on the left, by the preceding observations. The strictness witnesses in order are respectively $a_X,a_Z$ and $a_Z,a_X,a_Y$. Their weights are listed below.

| Exponent | $w$ | $Z$ | $L$ |
| --- | ---: | ---: | ---: |
| $a_X$ | $1$ | $0$ | $1$ |
| $a_Y$ | $\sqrt{2}$ | $0$ | $0$ |
| $a_Z$ | $0$ | $1$ | $1$ |

The finite checks in Lean cover the three defining inequalities at each of $a_X,a_Y,a_Z$ and the five consecutive inclusions displayed above, each tested at its indicated witness. All nine membership inequalities hold. In each strictness test the left weight is zero and the right weight is positive. The checks use numeric normalization and the nonnegativity and positivity of $\sqrt{2}$.

Both steps of the three-element chain satisfy the shift condition. For the step from $P_0$ to $P_w$, take $a=(x_a,y_a,z_a)\in M$ and set $t=(0,0,Z(a)+L(a))$. The last coordinate is nonnegative, so $t\in M$ and $w(t)=0$. If $w(b)\ge w(a)$, set $d=b+t-a$ in $\mathbb Q^3$. Its three defining weights are nonnegative by the identities

$$
w(d)=w(b)-w(a),\qquad Z(d)=Z(b)+L(a),\qquad L(d)=L(b)+Z(a).
$$

Thus $d\in M$, it has weight zero for the identically zero map, and $a+d=b+t$.

For the step from $P_w$ to $P_{w+Z}$, take $t=0$. When $w(a)=w(b)=0$, both triples are on the vertical axis. The inequality $(w+Z)(b)\ge (w+Z)(a)$ then means that $d=b-a$ is on the nonnegative vertical axis, hence in $M$ with $w(d)=0$. This gives the required identity.

Any prime added to the three-element chain within $[P_0,P_{w+Z}]$ would have to be comparable with $P_w$, and the two shift arguments show that there is no prime strictly between either consecutive pair. The chain is therefore maximal in the interval. The four-element chain extends to an inclusion-maximal chain in the same interval by the maximal-chain extension theorem, which applies since a union of a chain of chain extensions ordered by inclusion is again a chain extension. This extension has at least four elements, even if it is infinite. Lean counts the two displayed finite subsets of $[P_0,P_{w+Z}]$ as having three and four distinct elements, respectively. If every maximal chain had the same finite cardinality, the first chain would force that cardinality to be three. The second chain and its extension would then give $4\le 3$, which Lean reduces to a contradiction.

### Universal catenarity of the base field

Let $k$ be a field. For a finitely generated $k$-algebra domain $D$, write $d(D)$ for its transcendence degree over $k$. By Noether normalization there is an injective $k$-algebra map from a polynomial ring $B=k[T_1,\ldots,T_n]$ to $D$ over which $D$ is integral. An injective integral map of $k$-algebra domains preserves transcendence degree, since a transcendence basis of the smaller domain stays algebraically independent and the extension of fraction fields is algebraic. The polynomial variables give a transcendence basis of $B$, so $d(D)=n$ is finite.

For every nonzero prime $Q$ of $D$, we have $d(D/Q)<d(D)$. Indeed, $D/Q$ is again a finitely generated $k$-algebra domain. Normalize it by a polynomial ring in $m=d(D/Q)$ variables, and lift the images of the variables to elements $t_1,\ldots,t_m$ of $D$. Evaluation at the lifts followed by the quotient map is the injective normalization map, so the lifts are algebraically independent. If $d(D)\le m$, they form a transcendence basis since their number already reaches the transcendence degree. Put $B'=k[t_1,\ldots,t_m]$. The quotient is injective on $B'$, giving $Q\cap B'=0$, and every element of $D$ is algebraic over the fraction field of $B'$. For a nonzero $a\in Q$, clear denominators in an algebraic relation and cancel the lowest power of $a$ to get a relation in $D$ with a nonzero constant term in $B'$. All other terms are multiples of $a$, so that constant belongs to $Q\cap B'$, a contradiction.

If $Q$ is minimal among the nonzero primes of $D$, then $d(D)=d(D/Q)+1$. To prove this, use a normalization $B\hookrightarrow D$ as above and let $q=Q\cap B$. The prime $q$ is nonzero. Indeed, the same algebraic-relation argument gives a nonzero element of $Q\cap B$ from any nonzero element of $Q$, since $D$ is integral over $B$. The polynomial ring $B$ is a unique factorization domain, so factoring a nonzero element of $q$ and using primality yields a prime factor $g\in q$. The nonzero prime $(g)$ must equal $q$. If $(g)\subsetneq q$, going down gives a prime strictly below $Q$ contracting to $(g)$. Going down applies to this integral extension of domains because $B$ is a polynomial ring over a field and hence integrally closed. The resulting prime is nonzero by its contraction, contradicting minimality.

The induced map $B/(g)\to D/Q$ is injective by contraction and integral by passage to the quotient. To bound the transcendence degree of $B/(g)$ from below, choose a variable $T_j$ of positive degree in $g$. Such a variable exists since a prime element is nonzero and a nonunit, while nonzero constants over a field are units. A nonzero multiple of $g$ has positive degree in $T_j$ by additivity of degree over the domain of polynomials in the other variables. Hence the polynomial subring on the other $n-1$ variables injects into $B/(g)$. Thus $d(D/Q)=d(B/(g))\ge n-1$. The strict decrease already proved gives $d(D/Q)<n$, so $d(D/Q)=n-1$.

Now let $A$ be any finitely generated commutative $k$-algebra, and assign to each prime $p$ the natural number $d(A/p)$. Each quotient is a finitely generated domain. For $p\subsetneq q$, the ideal $q/p$ is a nonzero prime in $A/p$, with quotient isomorphic to $A/q$. If there is no prime strictly between $p$ and $q$, then $q/p$ is minimal among the nonzero primes of $A/p$ by the prime correspondence for quotients. The assigned number therefore decreases strictly along prime inclusions and decreases by exactly one across a pair with no intermediate prime.

In a closed prime interval $[p,q]$, every maximal chain contains the endpoints, which are comparable with every prime in the interval. The assigned numbers inject that chain into the finite integer interval $[d(A/q),d(A/p)]$. If an integer in the interval were missing, choose the chain elements with the closest assigned numbers above and below it. They are consecutive in the chain, and their assigned numbers differ by at least two. There must then be an intermediate prime, which can be added to the chain because all existing elements lie at or below the lower prime or at or above the upper prime. This contradicts maximality. Thus every maximal chain has exactly $d(A/p)-d(A/q)+1$ elements, proving catenarity. Finally $\mathbb Q$ is Noetherian because its only ideals are zero and the whole field. Applying the catenarity argument with $k=\mathbb Q$ proves that $\mathbb Q$ is universally catenary. Taking $r=3$ and the monoid constructed above now refutes the universal assertion.

## Lean statements

- `OMA.S_mo_212537.IsCatenary` defines catenarity using the extended cardinalities of maximal chains. `OMA.S_mo_212537.IsUniversallyCatenary` requires Noetherianity and catenarity of all finite-type commutative algebras. `OMA.S_mo_212537.main` is the upstream universal assertion being refuted. [Lean statement](statement.lean)
- `OMA.Mo212537.mon` defines the monoid of rational triples. `OMA.Mo212537.domainMon` proves that its monoid algebra over a field is a domain. `OMA.Mo212537.prime` constructs the weight-kernel prime, `OMA.Mo212537.saturated` rules out intermediate primes under the shift hypothesis, and `OMA.Mo212537.w_shift` and `OMA.Mo212537.z_shift` supply the shifts for the two consecutive inclusions. `OMA.Mo212537.bad_interval` turns the two chains into the cardinality obstruction used by `OMA.Mo212537.noncatenary`.
- `OMA.Mo212537.rank_quotient_lt` proves the strict transcendence-degree drop for a nonzero prime quotient of a finite-type domain over a field, and `OMA.Mo212537.adjacent_rank` proves a drop of one for a minimal nonzero prime. `OMA.Mo212537.affine_pair` applies these facts to pairs of primes, and `OMA.Mo212537.ranked_catenary` deduces the chain cardinality from the order and rank conditions. `OMA.Mo212537.affine_catenary` concludes catenarity for finite-type commutative algebras over a field.
- `OMA.disproof` negates the type of `OMA.S_mo_212537.main` using $R=\mathbb Q$, $r=3$ and the displayed $M$. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/212537>) — Fred Rohrer  
Formal statement — credited to @deepqntm
