# The logarithmic proportion of Hardin's tableaux throughout sublinear height

Let $T(r,n)$ be the number of fillings of an $r$ by $n$ rectangle with each of $1,\ldots,rn$ used once and strict increase to the right, down, down-left and down-right whenever both cells exist. Let $H(r,n)$ be the count with only rightward and downward comparisons. Set $R(r,n)=4^{\binom r2}T(r,n)/H(r,n)$. [Hardin's array, OEIS A181196](https://oeis.org/A181196/internal)

**Theorem.** For every sequence of positive integer heights $r=r(n)$ with $n\to\infty$, $r\to\infty$ and $r/n\to0$, one has

$$
\log R(r,n)\sim\frac{r^3}{4n}.
$$

Here and below the logarithm is natural. The height sequence may be nonmonotone.

## The cut and its strict contribution

Cut a restricted tableau at an independently chosen rank with law $\mathrm{Bin}(rn,1/2)$. Give every tableau total weight one across the cuts. The lengths of the filled portions of the rows decrease weakly, with ties only at zero or $n$. In fact an adjacent tie at a length $0<u<n$ would require the upper row's cell in column $u+1$ to precede the included lower cell in column $u$.

For a strict cut let $`x_1>\cdots>x_r`$ be the lengths. Shifting row $i$ right by $i-1$ makes the prefix a straight shifted diagram, in which ordinary shifted row and column comparisons capture the original constraints. Indeed, a lower cell in original column $j$ has a predecessor in the upper row at column $j+1$ by strictness, so the shifted comparisons imply the original vertical comparison to column $j$. The downward-right comparisons follow from the horizontal and vertical ones. Conversely, every strict length tuple in the rectangle is an order ideal because each included lower cell has all its predecessors in the upper row. Any linear extension of the prefix can therefore be followed by any linear extension of the complementary suffix. Reflecting the suffix by $180^\circ$ and reversing its labels gives the strict lengths $`n-x_r,\ldots,n-x_1`$. Write $`\Delta(x)=\prod_{i<j}(x_i-x_j)`$ and $c=\binom r2$. The two shifted hook formulas and the binomial rank weight give the cut weight

$$
\frac{(rn)!}{2^{rn}(n!)^r}
\frac{\Delta(x)^2\prod_i \binom{n}{x_i}}{\prod_{i<j}(x_i+x_j)(2n-x_i-x_j)}.
$$

A zero part contributes factors equal to one in the shifted hook formula. This decomposition and its ratio to the ordinary cut are detailed in the preceding edition. [Shifted decomposition, Vera López et al., Theorem 3.9](https://doi.org/10.1016/j.laa.2017.05.027) · [Preceding edition](https://github.com/Toolbloxindex/solved-problems/tree/v1.73.0/results/a181196-growing-height)

Take $m=n-r+1$. An ordinary rectangle with $r$ rows and width $m$ cut at a $\mathrm{Bin}(rm,1/2)$ rank has shifted coordinates $`x_i=\mu_i+r-i`$ for its weakly decreasing row lengths $`\mu_i`$. These coordinates range over all $r$-subsets of $\{0,\ldots,n\}$ in decreasing order. The ordinary dimension formula for the prefix and reversed complement gives the weight

$$
\frac{(rm)!}{2^{rm}(n!)^r}\Delta(x)^2\prod_i\binom{n}{x_i}.
$$

These weights sum to $H(r,m)$. Their normalized law is the symmetric Krawtchouk ensemble, denoted here by $`\mathbb P_*`$. Put $`y_i=x_i-n/2`$. For $`y=(y_1,\ldots,y_r)`$ define

$$
F(y)=\prod_{i<j}\left(1-\frac{(y_i+y_j)^2}{n^2}\right)^{-1},\qquad
P_r(t)=\prod_{i=0}^{r-1}\prod_{j=0}^{r-2}(1+(i-j)t).
$$

For $1\le r\le n$ the normalized strict contribution and the full ratio are

$$
A(r,n)=P_r(1/n)\mathbb E_*F,\qquad
R(r,n)=A(r,n)+4^{\binom r2}E_{\rm bad}(r,n)/H(r,n),
$$

where $`E_{\rm bad}`$ is the total weight of tied cuts. To see the prefactor, divide the two cut weights and apply $`H(r,n)=(rn)!\prod_{i=0}^{r-1}i!/(n+i)!`$. The resulting ratio of factorials is $`\prod_i (n+i)!/(m+i)!`$, divided by $n^{2c}$ by the normalization of the pair factors. Also $`p_1=\sum_i y_i`$ is the ordinary cut rank minus $rm/2$.

## Weighted quadratic moments

For a function $g$ on the sites, the product expectation is the Gram determinant

$$
\mathbb E_*\prod_i g(y_i)=\det\nolimits_P(Pg(J)P).
$$

Here $J$ is multiplication by $y=x-n/2$ in the orthonormal polynomial basis for $`w(x)=2^{-n}\binom nx`$, $P$ projects onto the first $r$ degrees, and the determinant is on the range of $P$. To obtain the identity, multiply each row of the first $r$ orthonormal columns by the square root of the binomial weight. The squared minors are proportional to $`\Delta(x)^2\prod_iw(x_i)`$, with total one. Multiplying by $g$ at the chosen sites and summing is Cauchy–Binet. The one-site mean identity is $`\mathbb E_*\sum_i g(y_i)=\mathrm{tr}(Pg(J)P)`$.

The normalized elementary symmetric monomials in $n$ independent fair signs form this basis. Multiplying by half the sign sum adds or removes one sign, so the matrix $J$ has zero diagonal and edge square $`a_k^2=k(n+1-k)/4`$ between degrees $k-1$ and $k$. Use zero for the missing edges. Let $`p_2=\sum_i y_i^2`$ and put

$$
U=(r-2)p_2/n^2,\qquad V=p_1^2/n^2,\qquad
U+V=\sum_{i<j}(y_i+y_j)^2/n^2
$$

for $r\ge2$. Taking the trace of $J^2$ over the first $r$ degrees gives

$$
\mathbb E_*p_2=\frac{r^2n}{4}-\frac{r(r-1)(2r-1)}{12}.
$$

In particular $`\mathbb E_*U\sim r^3/(4n)`$ when $r\to\infty$ and $r=o(n)$. The sign representation of the centered binomial rank gives $`\mathbb P_*(|p_1|>u)\le 2\exp(-2u^2/(rm))`$ by exponential Markov and $\cosh z\le e^{z^2/2}$. Integration yields for each fixed $t>0$

$$
\mathbb E_*e^{tV}\le 1+\frac{2t}{2n^2/(rm)-t}=1+O_t(r/n)
$$

when $r=o(n)$.

We next prove that for every fixed $t>0$ and growing $r=o(n)$,

$$
\log\mathbb E_* e^{tU}\sim \frac{t r^3}{4n}.
$$

Write $a=t(r-2)/n^2$ and fix $\epsilon>0$. Let $d=r+\lfloor\epsilon r\rfloor$ and let $`J_d`$ be the first $d$ rows and columns of $J$. Eventually $d\le n+1$. For $0\le k\le d-r$ the first $r$-by-$r$ blocks of $J^{2k}$ and $`J_d^{2k}`$ agree. A path between two degree indices at most $r-1$ needs at least $k+1$ steps on each side of its maximum to reach degree $r+k$, hence cannot do so in $2k$ steps. Comparing the convergent series on the range of $P$ gives the positive semidefinite order bound

$$
P e^{a J^2}P\ \le\ P e^{a J_d^2}P + D,\qquad
D=\sum_{k>d-r}\frac{a^k}{k!} P J^{2k}P.
$$

The omitted terms from the truncated matrix's series are positive semidefinite. The positive matrix $`P e^{a J_d^2}P`$ is at least the identity on the range of $P$. For positive $M\ge I$ and $D\ge0$ one has $\log\det(M+D)\le\log\det M+\mathrm{tr}D$, by conjugating with the inverse square root of $M$ and using $\log(1+u)\le u$. The eigenvalues of the compression of $`e^{aJ_d^2}`$ are bounded above by its largest $r$ eigenvalues by the min-max principle. All its eigenvalues are at least one. Thus

$$
\log\det\nolimits_P(P e^{a J_d^2}P)\le a\,\mathrm{tr} J_d^2\le\frac{a n d^2}{4}.
$$

For the error, a degree walk of length $2k$ starting and ending at the same degree below $r$ uses edges with index at most $r+2k$. Each edge is crossed in pairs, and its square is at most $n(r+2k)/4$. Counting at most $4^k$ step sequences gives

$$
\mathrm{tr}(PJ^{2k}P)\le r[n(r+2k)]^k.
$$

Using $k!\ge(k/e)^k$ and $k>\epsilon r$ for every term in $D$, we get, with a constant $`C_{\epsilon,t}`$ independent of $n,r$,

$$
\mathrm{tr}D\le r\sum_{k>d-r}
  \left(\frac{e t(r-2)(r+2k)}{nk}\right)^k
\le r\sum_{k>d-r}(C_{\epsilon,t}r/n)^k
=O_{\epsilon,t}(r^3/n^2).
$$

The last estimate holds once $d-r+1\ge2$ and $`C_{\epsilon,t}r/n\le1/2`$. The determinant bound gives a limiting upper coefficient $(1+\epsilon)^2$ times $t/4$ at scale $r^3/n$. Letting $\epsilon$ decrease to zero and using Jensen for the lower bound proves the quadratic moment equivalent. For any fixed $r\ge2$ the same calculation gives $`\log\mathbb E_*e^{tU}=O_{r,t}(1/n)`$ by bounding the geometric sum starting at one.

## The reciprocal product

For two distinct integer sites $x,z$ the pair factor is $G(x,z)=n^2/((x+z)(2n-x-z))$. Both factors in the denominator are at least $|x-z|$ and at least one is at least $n$, so $G(x,z)\le n/|x-z|$. At most two sites are at any positive integer distance from a given site. For each chosen site, multiplication of all reciprocal factors incident to that site is therefore at most $(2n)^{r-1}/(r-1)!$. Put

$$
D_r=\log\frac{(2n)^{r-1}}{(r-1)!}\le(r-1)\log\frac{2en}{r-1}=o(n)
$$

when $r=o(n)$. Fix $0<\delta\le1/4$, let $K$ count the sites with $|y|>\delta n$, and put $`b_\delta=(1-4\delta^2)^{-1}`$. Every pair touching such a site is charged by $`D_r K`$, since its logarithmic factor is nonnegative. For the other pairs $`|y_i+y_j|\le2\delta n`$ and $`-\log(1-s)\le b_\delta s`$ for $0\le s\le4\delta^2$. Hence on the entire ensemble

$$
0\le\log F\le b_\delta(U+V)+D_r K.
$$

The mean number of far sites is exponentially small. In the trace bound for $`\mathbb E_*\sum_i y_i^{2k}`$, take $`k=\lfloor\delta^2 n/16\rfloor`$. Eventually $r\le\delta^2n/16$, and $`n(r+2k)/(\delta n)^2\le3/16`$. Consequently $`\mathbb E_*K\le r(3/16)^k=e^{-\Omega_\delta(n)}`$.

Apply Cauchy–Schwarz to the bound for $F$, using the rank-square estimate for the factor $`\mathbb E_* e^{2b_\delta V}`$. In the other factor the Gram representation gives

$$
\mathbb E_* e^{2b_\delta U+2D_r K}=\det\nolimits_P(M+B),\qquad M=P e^{aJ^2}P,\qquad a=2b_\delta(r-2)/n^2.
$$

Here $B$ is the compression of the nonnegative site multiplier $`e^{a y^2}(e^{2D_r}-1)\mathbf 1_{\{|y|>\delta n\}}`$. Since $`a y^2\le b_\delta r/2`$ and $`D_r=o(n)`$, one has

$$
\mathrm{tr} B\le e^{b_\delta r/2+2D_r}\mathbb E_* K=e^{-\Omega_\delta(n)}.
$$

The log determinant increase is at most this trace because $M\ge I$. The quadratic moment result now gives

$$
\limsup_{n\to\infty}\frac{4n}{r^3}\log\mathbb E_*F\le b_\delta.
$$

Here the logarithm of the rank-square expectation has size $`O_\delta(r/n)=o(r^3/n)`$. Sending $\delta$ to zero gives the upper coefficient one. The lower coefficient follows from Jensen and $\log F\ge U+V$. Finally,

$$
\log P_r(1/n)=\frac{\binom r2}{n}+O(r^4/n^2)=o(r^3/n)
$$

for growing $r=o(n)$, by summing the linear terms and bounding the quadratic remainders. We have shown $`\log A(r,n)\sim r^3/(4n)`$ for growing sublinear height. For fixed $r\ge2$ the same upper bounds give $`\log A(r,n)=O_r(1/n)`$ since the quadratic and rank-square bounds are $`O_r(1/n)`$, the far-site error is exponentially small, and the prefactor has logarithm $`O_r(1/n)`$. The lower bound for fixed height follows from $F\ge1$ and the prefactor bound. For $r=1$, $A(1,n)=R(1,n)=1$.

## Tied cuts

There is a recursion that pays for just one row at a time. In a tied cut the last row is empty or the first row is full. Delete the last row in the first case. The remaining entries, renumbered in order, give a restricted $(r-1)$ by $n$ tableau. A deleted last row can be reconstructed from the set of its $n$ label positions, by placing the labels in increasing order. Counting all possible interleavings of that row with the other entries is an upper bound. For any fixed tableau of the smaller rectangle, among the $\binom{rn}{n}$ interleavings, the total cut weight for which none of the designated positions belongs to the prefix is $2^{-n}\binom{rn}{n}$. Indeed, if the designated positions are uniformly chosen and independent of the binomial rank, their disjointness from the initial interval of length $k$ has the same probability as their disjointness from a uniformly random $k$-subset. Mixing these subsets with the binomial rank gives independent inclusion with probability $1/2$. Reflection and label reversal give the same bound when the first row is full. Thus

$$
E_{\rm bad}(r,n)\le 2^{1-n}\binom{rn}{n}T(r-1,n).
$$

Deletion leaves all original comparisons within the smaller rectangle. The ordinary hook formula gives

$$
\binom{rn}{n}\frac{H(r-1,n)}{H(r,n)}
=\binom{n+r-1}{r-1}.
$$

Accordingly, for $2\le s\le r$, with $\beta(s,n)=2^{1-n}4^{s-1}\binom{n+s-1}{s-1}$, the exact decomposition implies

$$
R(s,n)\le A(s,n)+\beta(s,n)R(s-1,n).
$$

The coefficients increase with $s$, and for $r=o(n)$ one has $\log\beta(r,n)\le -n\log 2+o(n)$ by the bound $\binom Nk\le(eN/k)^k$. Iterating, using $R(1,n)=A(1,n)=1$, gives

$$
A(r,n)\le R(r,n)\le\frac{\max_{1\le s\le r}A(s,n)}{1-\beta(r,n)}.
$$

The logarithm of the maximum is at most $(1+o(1))r^3/(4n)$. To see this, choose maximizing heights $s=s(n)$. Along any subsequence one may pass to a further subsequence with a fixed $s$, or with $s\to\infty$. In the first case the logarithm is $O_s(1/n)=o(r^3/n)$. In the second $s=o(n)$ and the strict-cut equivalent gives the assertion using $s\le r$. The denominator contributes $o(r^3/n)$ to the logarithm, even when $r^3/n$ tends to zero. The strict contribution supplies the matching lower bound and proves the theorem.

## Prior results and reproducibility

The preceding edition gave the cubic-width limit and the logarithmic equivalent for growing $r$ with $r^2\log n=o(n)$, together with the lower bound for all growing $r=o(n)$. The estimate here supplies the matching upper bound throughout that last range. Hardin's array gives exact counts and reports empirical recurrences in several fixed widths. The shifted enumeration and the Krawtchouk cut law used here are prior work. Chan's asymptotic treats a fixed periodic pattern, and Dal Zovo's independent 2026 preprint gives a different finite counting representation of the solid strips through open TASEP. The proof above uses distance multiplicities, a finite leading block of the quadratic multiplication matrix and one-row deletion for tied cuts. [Preceding edition](https://github.com/Toolbloxindex/solved-problems/tree/v1.73.0/results/a181196-growing-height) · [Ordinary ensemble](https://arxiv.org/abs/2111.12426) · [2019 ensemble moments](https://arxiv.org/abs/1907.12884) · [Chan](https://arxiv.org/abs/1803.05594) · [Dal Zovo](https://arxiv.org/html/2605.29520v1)

The companion Python program checks literal small tableaux, the interleaving weight and the two-end factors, as well as the finite matrix identities. These are exact reproducibility checks. The asymptotic theorem is proved by the written argument.
