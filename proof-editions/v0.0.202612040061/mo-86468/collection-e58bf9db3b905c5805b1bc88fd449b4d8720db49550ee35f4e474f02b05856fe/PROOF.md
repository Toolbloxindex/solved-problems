# An integer Heisenberg group counterexample to right-invariant maximization with a left-invariant outer mean

## Source and exact scope

Valerio Capraro's problem asks whether, for every countable amenable group, bounded real function, and right-invariant outer mean, a left-invariant inner mean maximizes the iterated integral over all finitely additive probability measures used as inner means. In the source's notation, the right-invariant means are $L$ and the left-invariant means are $R$. [A variational principle for amenable groups](https://mathoverflow.net/questions/86468)

The statement in the upstream repository at commit `7f5e0bbdd1037c502ba75c1568f45719830447b6` (statement credited to @max-otc) takes a left-invariant outer mean and asks for a right-invariant maximizer. The counterexample to that variant is a supporting result for Capraro's problem.

A mean on a group $G$ is a positive linear functional on the bounded real functions on $G$, normalized by $m(1)=1$. This models a finitely additive probability measure, with the mass of a set given by the mean of its indicator. In Lean the map is defined on all real functions, and the mean axioms and translation invariance are imposed on bounded functions. Left invariance means $m(x\mapsto g(ax))=m(g)$ for every $a\in G$ and bounded $g$. Right invariance uses $g(xa)$ instead. Amenability means that a left-invariant mean exists. For bounded $f$, the functional in the Lean statement is
$$
\Phi_{f,\lambda}(\mu)=\lambda\bigl(y\mapsto\mu(x\mapsto f(xy))\bigr),
$$
with the mean in $x$ taken first.

For the strip indicator on the integer Heisenberg group and the left-invariant outer mean constructed below, placing all the mass at the identity in the inner integral gives value $1$. Every right-invariant choice for the inner mean gives at most $1/2$.

**Counterexample.** There exist a countable group $G$ admitting a left-invariant mean, a bounded function $f\colon G\to\mathbb R$, and a left-invariant mean $\lambda$ on $G$ such that for every right-invariant mean $\rho$ on $G$ there is a mean $\mu$ on $G$ with $\Phi_{f,\lambda}(\rho)<\Phi_{f,\lambda}(\mu)$.

## Proof

### A translation-invariant mean on the integers

Fix an ultrafilter $\mathcal U$ on $\mathbb N$ containing all tails. The ultrafilter extension theorem applies because the tail filter is proper. For a bounded $g\colon\mathbb Z\to\mathbb R$, set
$$
A_n(g)=\frac{1}{n+1}\sum_{j=0}^n g(j).
$$
If $|g(j)|\le C$ for all $j\in\mathbb Z$, the triangle inequality gives $|A_n(g)|\le C$ for all $n\in\mathbb N$. The image ultrafilter of the averages contains the compact interval $[-C,C]$, so it converges to a point of that interval by the compactness theorem for ultrafilters. The limit is unique because $\mathbb R$ is Hausdorff. Write $M(g)$ for this limit. The total map in Lean uses zero when no ultrafilter limit exists.

Finite sums are additive and homogeneous, and addition and scalar multiplication commute with real limits. The sums of bounded functions and their scalar multiples remain bounded by the triangle inequality and the absolute-value product rule. Thus $M$ is linear on bounded functions. For pointwise nonnegative $g$, all averages are nonnegative, so the limit is nonnegative by closedness of $[0,\infty)$. More generally, if $g$ is bounded and $g(j)=d$ for every $j\ge 0$, every average is $d$ and $M(g)=d$. In particular $M(1)=1$.

For the unit shift, cancellation at the common indices gives
$$
A_n(j\mapsto g(j+1))-A_n(g)=\frac{g(n+1)-g(0)}{n+1}.
$$
Its absolute value is at most $2C/(n+1)$, so the difference tends to zero by the squeeze theorem. This ordinary limit also holds along $\mathcal U$, which contains every tail. The shifted function has the same bound $C$, so both ultrafilter limits exist and their difference is zero. Applying unit-shift invariance to $j\mapsto g(j-1)$ gives invariance under the negative unit shift. Iterating gives $M(j\mapsto g(j+k))=M(g)$ for every $k\in\mathbb Z$.

We will use two facts about means. For any mean $m$, normalization and homogeneity give $m(d)=d$ on the constant function with value $d$. If bounded $g,h$ satisfy $g\le h$ pointwise, then $h-g$ is bounded and nonnegative. Additivity applied to $h=g+(h-g)$ gives $m(g)\le m(h)$. Comparing with the constants $-C$ and $C$ shows that $|m(g)|\le C$ whenever $|g|\le C$. Consequently an iterated mean is well defined on bounded functions. At each stage the output as a function of the remaining variables has the same bound. The resulting functional is a mean by applying linearity, positivity, and normalization first to the inner means and then to the outer one. Evaluation at a point is also a mean, since these axioms hold pointwise.

### The group and the outer mean

Let $G$ be the integer Heisenberg group in coordinates $(a,b,c)$, with multiplication
$$
(a,b,c)(u,v,w)=(a+u,b+v,c+w+av).
$$
For a third element $(p,q,r)$ the central coordinate of the left-associated product is $c+w+r+av+(a+u)q$, and for the right-associated product it is $c+w+r+uq+a(v+q)$. These agree by distributivity, and the first two coordinates associate by integer addition. The identity $e=(0,0,0)$ acts on both sides by the multiplication formula. Substitution on either side shows that $(-a,-b,-c+ab)$ is the inverse of $(a,b,c)$. The group is countable because its elements are integer triples.

The outer mean $\lambda$ averages first over $a$, then over $c$, then over $b$.
$$
\lambda(g)=M\bigl(b\mapsto M(c\mapsto M(a\mapsto g(a,b,c)))\bigr).
$$
The facts about iterated means show that $\lambda$ is a mean. To verify left invariance, fix $x=(u,v,w)\in G$ and a bounded $g$. Left multiplication changes $(a,b,c)$ into
$$
x(a,b,c)=(a+u,b+v,c+w+ub).
$$
For fixed $b,c$, translation invariance of $M$ in $a$ removes the shift by $u$. For fixed $b$, the shift in $c$ is the constant $w+ub$, so translation invariance in $c$ removes it. The outer application in $b$ removes the shift by $v$. Each function to which translation invariance is applied is bounded by the original bound for $g$, by the bound for means. Hence $\lambda$ is left-invariant and also witnesses amenability of $G$.

### The strip and its right translate

Let $f$ be the indicator of the strip defined by $-a<2c<a$. Then $|f|\le 1$. For fixed $b,c\in\mathbb Z$, take $k=|2c|+1$. Every $n\in\mathbb N$ satisfies $n+k>|2c|$, so
$$
-(n+k)<2c<n+k.
$$
Thus the function $a\mapsto f(a+k,b,c)$ equals one on the nonnegative integers. Its mean is one by the formula for averages of functions constant there. Translation invariance gives $M(a\mapsto f(a,b,c))=1$. The means in $c$ and $b$ therefore give $\lambda(f)=1$.

Take $s=(0,1,0)$. For $x=(a,b,c)$ we have $xs=(a,b+1,c+a)$. The conditions $f(x)=1$ and $f(xs)=1$ cannot both hold. The first gives $2c>-a$, which implies $2(c+a)>a$, whereas the second requires $2(c+a)<a$. It follows that
$$
f(x)+f(xs)\le 1\qquad(x\in G).
$$
For arbitrary $(a,b,c)\in\mathbb Z^3$, Lean splits on the defining inequalities. The bound $|f|\le 1$ holds in both numerical cases $0$ and $1$. For the sum, the pairs $(0,0)$, $(0,1)$, and $(1,0)$ have sums $0$, $1$, and $1$, respectively. Integer arithmetic rules out $(1,1)$ by the conflicting inequalities above.

Let $\rho$ be any right-invariant mean. The translate $x\mapsto f(xs)$ is bounded by one and the sum with $f$ is bounded by two. Monotonicity, additivity, right invariance under $s$, and normalization give
$$
2\rho(f)=\rho(x\mapsto f(x)+f(xs))\le\rho(1)=1.
$$
Hence $\rho(f)\le 1/2$.

### Failure of maximization

For every mean $\mu$, the inner functions $x\mapsto f(xy)$ are bounded by one uniformly in $y$, so the function supplied to $\lambda$ is bounded by one as well. Take $\mu$ to be evaluation at $e$. Since $ey=y$,
$$
\Phi_{f,\lambda}(\mu)=\lambda(f)=1.
$$
For any right-invariant mean $\rho$ and each $y\in G$, right invariance gives $\rho(x\mapsto f(xy))=\rho(f)$. The outer mean of this constant is $\rho(f)$, so
$$
\Phi_{f,\lambda}(\rho)=\rho(f)\le\tfrac12<\Phi_{f,\lambda}(\mu).
$$
The uniform bound on the inner and outer means gives $|\Phi_{f,\lambda}(\mu)|\le 1$ for every mean $\mu$. Thus evaluation at $e$ attains the maximum, and every right-invariant mean falls short of it.

## Lean statements

- `OMA.S_mo_86468.main` is the universal maximizer statement. Its definitions `Bdd`, `IsMean`, `IsLeftInv`, `IsRightInv`, and `Phi` specify the boundedness, mean, invariance, and integration conventions. [Lean statement](statement.lean)
- In `OMA.P_mo_86468`, `cesaro`, `averagingFilter`, and `integerMean` define the finite averages, the tail ultrafilter, and their limit mean. The declarations `cesaro_bdd` and `tendsto_integerMean` give the bound and convergence, and `cesaro_const_nat` and `integerMean_const_nat` give the constant value on functions constant at nonnegative integers. The declarations `integerMean_isMean`, `integerMean_succ`, and `integerMean_shift` establish the mean axioms, unit-shift invariance, and invariance under all integer shifts.
- The declarations `mean_const`, `mean_mono`, and `mean_abs_le` give the values on constants, monotonicity on bounded functions, and preservation of uniform bounds. The declarations `evalMean_isMean` and `integrateMeans_isMean` show that point evaluation and integration of a family of means produce means.
- The type `Heisenberg` and its group and countability instances supply the group of integer triples. The declarations `heisenbergMean_isMean` and `heisenbergMean_leftInv` establish the properties of the iterated mean `heisenbergMean`. The declarations `strip_bdd`, `heisenbergMean_strip`, `strip_disjoint`, and `rightInv_strip` give the bound on the indicator `strip`, its full mass under the constructed mean, the pointwise inequality for the translate by `horizontalStep`, and the bound of one half for every right-invariant mean.
- `OMA.disproof` proves the negation of the type of `OMA.S_mo_86468.main`. It applies the proposed maximizing inequality to evaluation at the identity and contradicts the bound for right-invariant means. [Lean proof](proof.lean)
