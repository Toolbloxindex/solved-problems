# Products of subgroups of a unipotent algebraic group over arbitrary algebras

Let $G$ be a unipotent algebraic matrix group over an algebraically closed field $k$ of characteristic zero, with closed algebraic subgroups $H$ and $K$. Write $(HK)_{\mathrm{red}}$ for the reduced closed subvariety defined by all polynomials vanishing on the product of their $k$-points. Then for every commutative $k$-algebra $R$,

$$
(HK)_{\mathrm{red}}(R)=H(R)K(R).
$$

The algebra $R$ may have nilpotents. The official LeftToSolve checker verified the argument in Lean 4. [Original MathOverflow problem](https://mathoverflow.net/questions/401750)

## Polynomial factorization on the product

The span $D$ of the matrices $g-I$, for $g\in G(k)$, is closed under multiplication by the identity $(g-I)(g'-I)=(gg'-I)-(g-I)-(g'-I)$. Every element of $D$ has trace zero, as do all its positive powers. Newton identities in characteristic zero then show that every element of $D$ is nilpotent. A finite-dimensional nil algebra is nilpotent, so $D^N=0$ for some $N$.

For $a\in H(k)$, the binomial polynomial $a^t=\sum_j\binom tj(a-I)^j$ has a polynomial inverse $a^{-t}$. The sum is finite because $a-I$ is nilpotent. Each defining polynomial of $H$ vanishes along this path at every nonnegative integer $t$, and hence identically. Thus the path and its inverse take values in $H$. The same holds for $b^t$ in $K$.

We construct polynomial matrices $P,Q$ such that $P(x)\in H(k)$, $Q(x)\in K(k)$ and $x=P(x)Q(x)$ on $HK$. More generally construct them where $x-I\in W\subseteq D$ for any linear subspace $W$ stable under left multiplication by $H$ and right multiplication by $K$. Use induction on $\dim W$. The case $W=0$ has $P=Q=I$. In positive dimension, choose $r$ with $W\subseteq D^r$ and $W\not\subseteq D^{r+1}$. On $D^r/D^{r+1}$, the left and right multiplications act trivially. If all eligible $x-I$ lie in $W\cap D^{r+1}$, use induction there. Otherwise take $a\in H(k), b\in K(k)$ for which $ab-I$ is an eligible difference outside $D^{r+1}$. Choose a linear functional $f$ that vanishes on $W\cap D^{r+1}$ and is nonzero on $ab-I$.

The point $a^t x b^t$ stays in $HK$. Modulo $D^{r+1}$ its difference from $I$ is $x-I+t(ab-I)$. At nonnegative integer $t$ this last identity follows by repeatedly multiplying by $a$ and $b$, and each difference stays in $W$ by stability. Polynomial interpolation extends both properties to every $t$. Taking $t=-f(x-I)/f(ab-I)$ puts the new difference in $W\cap\ker f$, a proper stable subspace. The inductive factors for $a^t x b^t$, multiplied on the outside by $a^{-t}$ and $b^{-t}$, give polynomial factors for $x$. This completes the construction with $W=D$.

## Passing the identities to $R$

Every defining polynomial of $H$ composed with $P$ vanishes on $HK$, as does each defining polynomial of $K$ composed with $Q$. The entries of $P(x)Q(x)-x$ vanish there as well. At a point of $(HK)_{\mathrm{red}}(R)$, all these polynomial identities still hold by the definition using the vanishing ideal. This gives the factorization over $R$.

Conversely, let $f$ vanish on $HK$. For a fixed $k$-point $h$ of $H$, the polynomial $f(hY)$ vanishes on $K$, so $f(hY_R)=0$ for each $Y_R\in K(R)$. Expand the coefficients of $f(XY_R)$ in a $k$-basis of the finite-dimensional subspace of $R$ they span. Each resulting $k$-polynomial in $X$ vanishes on $H(k)$, hence at all $X_R\in H(R)$. Thus $f(X_RY_R)=0$ for every such $f$, proving the other inclusion.
