# An exhaustive, separated filtration by powers of a unit in a subring of a commutative ring gives a nonarchimedean positive-power infimum and rules out uniformly bounded root-closed subrings if a nonzero nilpotent exists

## Source and exact scope

The MathOverflow problem asks whether its proposed infimum for a complete Tate Huber ring satisfies the strong triangle inequality. It gives the candidate values as $e^{k/m}$ with $m\ge 0$. The theorem takes $m>0$ because the quotient is undefined at $m=0$. Sasha is credited for the source problem. [MathOverflow problem](https://mathoverflow.net/questions/344844)

The Lean statement comes from the upstream repository at commit `3c3a7efbd4b8b0ec4d8d985cdea228a1323dae97` (statement credited to @marcusbuffett).

In a commutative ring, start with a subring containing a unit of the ring. The subring must grow to cover the ring when multiplied by successive inverse powers of the unit, and its multiples by nonnegative powers must have only zero in common. Under these conditions, the infimum for a sum is at most the larger of the infima for its summands. If the ring contains a nonzero nilpotent, no subring closed under taking positive integral roots in the ambient ring can fit inside a single inverse-power multiple of the original subring.

In the Hausdorff Tate Huber setting, the sets $\pi^n A_0$ for integers $n\ge 0$ form a neighborhood basis at zero and hence intersect in zero. Since $\pi\in A_0$, every $\pi^n$ with $n\ge j$ belongs to $\pi^j A_0$, giving $\pi^n\to 0$. For each $x$, continuity of multiplication gives $\pi^n x\to 0$, so $\pi^n x$ eventually belongs to the open subring $A_0$. The strong triangle inequality therefore answers the displayed question for the formula with positive exponents. The obstruction to bounded root-closed subrings is a supporting result. Banachizability and the proposed characterization by a unit of norm less than one fall outside the theorem's scope.

**Theorem.** Let $R$ be a commutative ring and let $A_0$ be a subring of $R$ containing a unit $\pi$ of $R$. Assume that for each $x\in R$ there is an integer $k\ge 0$ with $\pi^k x\in A_0$. Also assume that, for each $x\in R$, if $\pi^{-k}x\in A_0$ for every integer $k\ge 0$, then $x=0$. For $x\in R$, define

$$
\rho(x)=\inf\{\exp(k/m)\mid m\in\mathbb Z_{>0},\ k\in\mathbb Z,\ \pi^k x^m\in A_0\}.
$$

Then $\rho(x+y)\le\max\{\rho(x),\rho(y)\}$ for all $x,y\in R$. Furthermore, if $R$ contains a nonzero nilpotent, there is no subring $B\subseteq R$ with both of the following properties.

- There exists an integer $N\ge 0$ such that $\pi^Nb\in A_0$ for every $b\in B$.
- For every $x\in R$ and every integer $m>0$, membership $x^m\in B$ implies $x\in B$.

## Proof

### The gauge from the least exponent

Say that an integer $k$ clears $x$ if $\pi^kx\in A_0$. If $k$ clears $x$ and $\ell\ge k$, then $\ell$ clears $x$, since $\pi^{\ell-k}\in A_0$ and $A_0$ is closed under multiplication. Exhaustiveness gives at least one clearing exponent for each $x$. If $x\ne 0$, separatedness gives some $j\ge 0$ for which $-j$ fails to clear $x$. By monotonicity no exponent at most $-j$ can clear it. A nonempty set of integers bounded below has a least element, by translating by an integer lower bound and using the well-ordering of the nonnegative integers. Write $c(x)$ for this least exponent when $x\ne 0$.

Set $g(0)=0$ and $g(x)=\exp(c(x))$ for $x\ne 0$. For every $x$ and every integer $\ell$,

$$
g(x)\le \exp(\ell)\quad\Longleftrightarrow\quad \pi^\ell x\in A_0 .
$$

For $x\ne 0$ this follows from strict monotonicity of the exponential and the fact that the clearing exponents are exactly the integers at least $c(x)$. For $x=0$ both sides hold because $\exp(\ell)>0$ and $0\in A_0$.

Suppose that $x,y\ne 0$, and let $k=c(x)$ and $\ell=c(y)$. The exponent $\max\{k,\ell\}$ clears both elements and hence clears their sum by distributivity and closure of $A_0$ under addition. Thus

$$
g(x+y)\le \exp(\max\{k,\ell\})=\max\{g(x),g(y)\}.
$$

If either element is zero, the inequality follows directly from adding zero. Also, $x$ and $-x$ have the same clearing exponents because $A_0$ is closed under negation, so $g(-x)=g(x)$. For nonzero $x,y$, the identity

$$
\pi^{k+\ell}xy=(\pi^kx)(\pi^\ell y)
$$

shows that $k+\ell$ clears $xy$. The characterization of $g$ gives $g(xy)\le \exp(k+\ell)=g(x)g(y)$. If one factor is zero, both sides are zero. Since $g$ is nonnegative, the maximum bound also yields the ordinary triangle inequality. These properties make $g$ a ring seminorm. Finally, $0$ clears $1$ because $1\in A_0$, giving $g(1)\le\exp(0)=1$.

### The infimum over positive powers

For each $x$, let $V(x)$ denote the set of exponential values in the definition of $\rho(x)$. The set is bounded below by zero and is nonempty by exhaustiveness applied with $m=1$. The smoothing of $g$ is

$$
S_g(x)=\inf_{m\ge 1}g(x^m)^{1/m},
$$

where $m$ runs over positive integers and $1/m$ is a real exponent. These terms are nonnegative, so this infimum also exists.

Fix $m\ge 1$. If $x^m\ne 0$, put $k=c(x^m)$. Then $g(x^m)^{1/m}=\exp(k/m)$ belongs to $V(x)$, since $k$ clears $x^m$. If $x^m=0$, then every integer $k$ clears $x^m$. Given $\varepsilon>0$, take $k=\lfloor m\log\varepsilon\rfloor$. The floor inequality and $m>0$ give $k/m\le\log\varepsilon$, hence $\exp(k/m)\le\varepsilon$. It follows that $\rho(x)=0$ in this case, since a positive infimum would be contradicted by taking $\varepsilon$ equal to half of it. Consequently $\rho(x)\le g(x^m)^{1/m}$ in both cases, so $\rho(x)\le S_g(x)$.

Conversely, any member $\exp(k/m)$ of $V(x)$ comes from a pair for which $k$ clears $x^m$. The gauge characterization gives $g(x^m)\le\exp(k)$. Taking the positive real power $1/m$ preserves the inequality on nonnegative reals. Thus

$$
S_g(x)\le g(x^m)^{1/m}\le\exp(k/m).
$$

Since this holds for every member of $V(x)$, we get $S_g(x)\le\rho(x)$ and hence equality.

Mathlib's smoothing theorem `isNonarchimedean_smoothingFun` states that the smoothing of a nonarchimedean ring seminorm $g$ with $g(1)\le 1$ satisfies the strong triangle inequality. The gauge has both properties, so the equality $\rho=S_g$ gives the claimed inequality.

### The obstruction from a nonzero nilpotent

Suppose $x\ne 0$ and $x^m=0$ for some nonnegative integer $m$. Assume a subring $B$ has the stated bound with exponent $N$ and the stated root-closure property. For an arbitrary integer $k\ge 0$, set $y=\pi^{-(N+k)}x$. Since $x^{m+1}=x^m x=0$ and multiplication is commutative, $y^{m+1}=0\in B$. Root closure at the positive exponent $m+1$ gives $y\in B$. Applying the uniform bound to $y$ gives

$$
\pi^N y=\pi^{-k}x\in A_0 .
$$

This holds for every $k\ge 0$, so separatedness forces $x=0$, a contradiction.

## Lean statements

- `OMA.S_mo_344844.main` states the two conclusions of the theorem under the unit membership, exhaustion and separation hypotheses. [Lean statement](statement.lean)
- In namespace `OMA.Mo344844`, `Clears` expresses membership after multiplication by a unit power. `clears_mono` proves monotonicity in the exponent, and `least_clearing` gives a least exponent for each nonzero element.
- `gauge` defines $g$. `gauge_zero`, `gauge_eq_exp`, `gauge_nonneg` and `gauge_le_exp` give its value at zero, its exponential form on nonzero elements, its nonnegativity and its clearing criterion. `gauge_nonarchimedean`, `gauge_neg` and `gauge_mul` give the maximum inequality, invariance under negation and submultiplicativity. `clearingSeminorm` assembles the gauge as a ring seminorm.
- `clearingValues` defines $V(x)$. `values_bddBelow` and `values_nonempty` establish its lower bound and nonemptiness. `exp_rpow_nat` gives the exponential identity for positive roots, and `inf_values_eq_smoothing` proves $\rho=S_g$.
- `no_bounded_root_closed` proves the nilpotent obstruction from separatedness and the existence of a nonzero nilpotent.
- `OMA.solution` proves both conclusions. It transfers the strong triangle inequality from Mathlib's `isNonarchimedean_smoothingFun` and invokes the nilpotent obstruction for the second conclusion. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/344844>) — Sasha  
Formal statement — credited to @marcusbuffett
