# Arbitrarily many Roth approximations at each real exponent $\kappa>2$ to quadratic integers in $\mathbb{Z}[\sqrt{2}]\cap(0,1)$ with denominators bounded as the conjugate magnitude grows

## Source and exact scope

Vesselin Dimitrov's 2013 MathOverflow problem asks whether, for a fixed approximation exponent, the number of small solutions to Roth's inequality is uniformly bounded as the target ranges over algebraic integers of bounded degree. It also asks whether such a bound exists for the ring of integers of a fixed number field, allowing the bound to depend on the field. The thread contains only the question as of 4 December 2026. [MathOverflow problem](https://mathoverflow.net/questions/135626)

Statement credited to @romechenko in upstream commit `d74603ba3ba3b3a7e7097b4b81a043dafe6b5170`.

At any fixed exponent above two, one can ask for as many distinct rational approximations as desired and fix a common denominator bound. The bound can depend on the exponent and the requested count. For any threshold set afterward, there is a quadratic algebraic integer in $\mathbb{Z}[\sqrt{2}]$ whose other conjugate exceeds that threshold in absolute value. Its value in the embedding with $\sqrt{2}>0$ lies strictly between zero and one and has the requested approximations within the fixed denominator bound.

This contradicts the source problem's assertion that the total number of Roth approximations in degree at most two is bounded in terms of the exponent alone. For the question about small solutions, the checked theorem is a supporting result. Its approximation condition uses a denominator bound, and the connection with small solutions requires a height comparison. Every rational center in the construction lies in $(0,1)$, so for a reduced fraction $p/q$ with $q>0$ its logarithmic height is $\log\max(|p|,q)=\log q\le\log Q$. The logarithmic height of a quadratic algebraic integer is the average of $\log\max(1,|\beta|)$ over its two conjugates $\beta$. Here $0<\alpha<1$, so $h(\alpha)=\tfrac12\log\max(1,|a-b\sqrt{2}|)$. For any small-solution cutoff that tends to infinity along these targets as $h(\alpha)$ tends to infinity, choosing the conjugate threshold sufficiently large puts all the constructed approximations strictly below that cutoff.

**Theorem.** For every real $\kappa>2$ and every $N\in\mathbb{N}$, there exists a positive integer $Q$ such that for every real $T$ there are integers $a,b$ with $b\ne0$ and $N$ pairwise distinct rationals $r_i=p_i/q_i$ in lowest terms with $q_i>0$. The target $\alpha=a+b\sqrt{2}$ satisfies $0<\alpha<1$, is integral over $\mathbb{Z}$, has degree exactly two over $\mathbb{Q}$, and satisfies $|a-b\sqrt{2}|>T$. For every $i$, we have $q_i\le Q$ and $|\alpha-r_i|<q_i^{-\kappa}$.

## Proof

### A common interval for the approximations

Fix $\kappa>2$. By induction on $N$, we construct $N$ distinct rational centers $r_i\in(0,1)$ and an interval $(l,u)$ with $0\le l<u\le1$. Each center is at most $l$, and every point of the interval satisfies Roth's inequality with respect to every center. For $N=0$ take $(l,u)=(0,1)$ and the empty list.

Given such an interval, rational density gives a rational $r$ with $l<r<u$. If $q$ is its positive reduced denominator, then $q^{-\kappa}>0$. Set $v=\min(u,r+q^{-\kappa})$. We have $r<v\le u$, so $(r,v)$ is nonempty and contained in $(l,u)$. For every $x$ in $(r,v)$,

$$
|x-r|=x-r<v-r\le q^{-\kappa}.
$$

The old inequalities continue to hold by containment. The new center $r$ lies in $(0,1)$ and is distinct from all the old ones because they are at most $l$. All the centers are now at most the new left endpoint $r$. This proves the induction. Lean takes the supremum $D$ of the reduced denominators over $\mathrm{Fin}(N)$, the set of indices $0\le i<N$, using $D=0$ when $N=0$. The bound $Q=\max(1,D)$ is positive and bounds every denominator. The centers and $Q$ are fixed before choosing $T$.

### A target in the interval with a large conjugate

Write $s=\sqrt{2}$. The square-root identity $s^2=2$ and $s\ge0$ give $1<s<2$ by comparing squares. Put $\varepsilon=s-1$, so $0<\varepsilon<1$. Every power $\varepsilon^n$ has the form $x+ys$ with $x,y\in\mathbb{Z}$. The zeroth power has coefficients $(1,0)$, and multiplication by $s-1$ takes $(x,y)$ to $(2y-x,x-y)$ by $s^2=2$.

Let $T\in\mathbb{R}$. By the Archimedean property, choose an integer $m>\max(T,0)+1$. As the powers of $\varepsilon$ tend to zero, choose $n\in\mathbb{N}$ with $\varepsilon^n<(u-l)/m$, and put $\delta=m\varepsilon^n$. Thus $0<\delta<u-l$. The integer $k=\lfloor l/\delta\rfloor+1$ satisfies

$$
l<k\delta\le l+\delta<u.
$$

Indeed, the floor bounds give $l/\delta<k\le l/\delta+1$, and multiplication by $\delta>0$ preserves both inequalities.

With $\varepsilon^n=x+ys$ as above, set $a=kmx$ and $b=mky$. Then $\alpha=a+bs=k\delta$ lies in $(l,u)$ and hence in $(0,1)$. If $b=0$, then $\alpha=a$ would be an integer strictly between zero and one. Consequently $b$ is a nonzero multiple of the positive integer $m$, so $|b|\ge m$. For $\alpha'=a-bs$, the triangle inequality gives

$$
2|b|s=|\alpha-\alpha'|\le|\alpha|+|\alpha'|=\alpha+|\alpha'|.
$$

Using $s>1$, $\alpha<1$, and the choice of $m$, we get $|\alpha'|\ge 2|b|s-\alpha>2m-1>T$.

### Integrality, degree and conclusion

Integers are integral over $\mathbb{Z}$, and the power criterion for integrality says that an element with an integral positive integer power is itself integral. Apply it to $s^2=2$ to obtain integrality of $s$. Closure of integral elements under multiplication and addition yields the integrality of $\alpha=a+bs$.

The polynomial $(X-a)^2-2b^2$ in $\mathbb{Q}[X]$ vanishes at $\alpha$ because $(\alpha-a)^2=b^2s^2=2b^2$. Its degree is two since the squared monic linear term has degree two and the term subtracted is constant. The minimal polynomial of $\alpha$ over $\mathbb{Q}$ divides this polynomial and has positive degree since integrality over $\mathbb{Z}$ implies algebraicity over $\mathbb{Q}$. If $\alpha$ were rational, then $(\alpha-a)/b=\sqrt{2}$ would be rational since $b\ne0$, contrary to the irrationality of $\sqrt{2}$. A degree-one minimal polynomial would force its root $\alpha$ to be rational, so its degree is exactly two. The other root of the displayed quadratic is $\alpha'=a-bs$, which is therefore the conjugate.

Lean's numerical normalization checks $0\le2$ over $\mathbb{R}$ for the square-root identity and the absolute-value calculation, and checks $2\ne0$ over $\mathbb{N}$ for the integrality criterion.

Since $\alpha\in(l,u)$, every center from the induction satisfies the strict approximation inequality at $\alpha$. Their reduced denominators are at most $Q$, and they are pairwise distinct. This gives the required witnesses for every $T$.

## Lean statements

- `OMA.S_mo_135626.IsRothApproximation` defines the strict approximation inequality using the reduced denominator of a rational.
- `OMA.S_mo_135626.main` states the theorem, with the denominator bound quantified before the conjugate threshold. [Lean statement](statement.lean)
- `OMA.H135626.shrink_for_rational` chooses a rational in an open interval and a smaller interval to its right on which the inequality holds. `OMA.H135626.rational_window` iterates this step to produce an interval common to all $N$ distinct approximations.
- `OMA.H135626.sqrt_two_sq`, `OMA.H135626.one_lt_sqrt_two` and `OMA.H135626.sqrt_two_lt_two` give the square identity and the two bounds for $\sqrt{2}$. `OMA.H135626.sqrt_unit_pow` gives integer coefficients for powers of $\sqrt{2}-1$.
- `OMA.H135626.lattice_in_interval` constructs a target in the interval with nonzero $\sqrt{2}$ coefficient and conjugate magnitude above the threshold. `OMA.H135626.quadratic_integer` proves integrality and degree two for this form with nonzero $\sqrt{2}$ coefficient.
- `OMA.solution` proves the type of `OMA.S_mo_135626.main` by taking the finite supremum of the denominators, increasing it to at least one, and choosing a target after the threshold is given. [Lean proof](proof.lean)
