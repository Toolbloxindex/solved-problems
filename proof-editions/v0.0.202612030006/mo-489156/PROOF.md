# A regular local hypersurface with a nonclosed singular locus

There is a regular local ring $S$ of characteristic two and a nonzero $f\in\mathfrak m_S^2$ for which $S/(f)$ is a domain and its singular locus is dense. The generic point is regular, so the singular locus is not closed.

## The coefficient ring

Let $K=\mathbb F_2(u_0,u_1,\ldots)$ be a rational function field in independent variables. Set $K_n=K^2(u_0,\ldots,u_{n-1})$ and
$$
R=\bigcup_{n\ge0}K_n[[x,y]]\subset K[[x,y]].
$$
The variable $u_n$ does not belong to $K_n$. For example, the formal partial derivation with respect to $u_n$ annihilates the squares and the earlier variables while sending $u_n$ to one.

The ring $R$ is local with maximal ideal $(x,y)$, because units and decomposition into these generators can already be tested in a coefficient stage. It is Noetherian. For any ideal, extend it to the Noetherian ring $K[[x,y]]$ and choose finitely many original ideal elements generating the extension. Given any further original element and those generators, take a stage containing all of them. A $K_n$-linear projection $K\to K_n$ fixing $K_n$, applied coefficient by coefficient to the expression in the extended ideal, produces an expression already in $K_n[[x,y]]$. Thus the finitely many generators work in $R$. The chain $(0)\subset(x)\subset(x,y)$ and the two generators of the maximal ideal prove regularity and dimension two. In particular $(x)$ is prime by reduction to the one-variable series stages.

The same projection idea gives $\operatorname{Frac}(R)\cap K[[x,y]]=R$. If $A=HB$ for $A,B\in R$ and $0\ne B$, take a common coefficient stage for $A,B$. Apply its linear projection to the equality to get $A=H'B$ where $H'\in R$. Cancellation gives $H=H'$.

## A square with many approximations

Put $\ell_i=y-u_i^2 x$ and let
$$
H=\sum_{j\ge0}u_j\prod_{i=0}^j\ell_i\in K[[x,y]].
$$
The $j$-th summand is homogeneous of degree $j+1$, with coefficient $u_j$ on $y^{j+1}$. Hence $H$ has no single coefficient stage and does not belong to $\operatorname{Frac}(R)$. On the other hand $H^2\in R$, because its coefficients are squares. Set $g=x^2H^2$. If $H_i$ is the finite sum through $j=i$, then $H_i\in R$ and $H-H_i$ is divisible by $\ell_i$ in $K[[x,y]]$. Squaring gives
$$
g-(xH_i)^2\in \ell_i^2 R
$$
since all coefficients of the squared quotient belong to $K^2$.

## The singular points

Take $S=R[T]_{(x,y,T)}$ and $f=T^2-g$. This ring is regular local and $f$ is a nonzero element of the square of its maximal ideal. The polynomial is irreducible over $\operatorname{Frac}(R)$, since its only possible root in the larger fraction field is $xH$. Thus $S/(f)$ is a domain.

Each ideal $\mathfrak p_i=(\ell_i,T-xH_i)$ is prime in $S$, because its quotient is a localization of $R/(\ell_i)$. This latter quotient is a domain by the substitution $y=u_i^2x$ in every series stage. The prime has height two, using the chain through $(\ell_i)$ and the bound from its two generators. The primes are distinct because their contractions to $R$ are the distinct line ideals. In characteristic two the squared approximation above gives $f\in\mathfrak p_i^2$. The regular local ring $S_{\mathfrak p_i}$ has dimension two, and its quotient by $f$ has dimension one with unchanged cotangent-space dimension two. Each image prime $\mathfrak p_i/(f)$ is therefore a singular point of height one.

A nonzero element of a Noetherian domain belongs to only finitely many height-one primes, since those primes would be minimal over its principal ideal. It follows that the intersection of the displayed infinitely many primes is zero and their points are dense. The generic point, whose local ring is a field, completes the counterexample.

[Source problem](https://mathoverflow.net/questions/489156)
