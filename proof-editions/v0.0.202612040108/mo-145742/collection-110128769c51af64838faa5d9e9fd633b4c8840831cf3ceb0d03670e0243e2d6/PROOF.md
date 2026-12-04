# Counterexample for every finite nonzero velocity measure to weak relative compactness of $2\phi_\varepsilon+\varepsilon\phi_\varepsilon^2$ in $L^1$ on $(1,2]\times(0,1]^3$, with time-independent, locally integrable slices and a uniform weighted phase-space $L^2$ bound at positive times for $0<\varepsilon\le1$

## Source and exact scope

The problem asks whether time continuity into unweighted local $L^1$ and a uniform weighted phase-space $L^2$ bound on $\phi_\varepsilon$ imply weak relative compactness of $2\phi_\varepsilon+\varepsilon\phi_\varepsilon^2$ in $L^1_{\mathrm{loc}}(dt\,dx;L^1(M(v)\,dv))$. The catalogue credits TZakrevskiy for the problem. The upstream Lean repository gives the statement at commit `3c3a7efbd4b8b0ec4d8d985cdea228a1323dae97` (statement credited to @marcusbuffett). The Lean proof credits @Toolbloxindex. [MathOverflow problem](https://mathoverflow.net/questions/145742)

Write $X=\mathbb R^3_x\times\mathbb R^3_v$ and let $\nu$ be a velocity measure on $\mathbb R^3_v$. The weighted phase measure is $\lambda_\nu=dx\otimes\nu$, with Lebesgue measure in $x$. The box measure $\mu_\nu$ on $\mathbb R\times X$ restricts Lebesgue time to $(1,2]$ and Lebesgue position to $(0,1]^3$, and uses $\nu$ on the whole velocity space. Local integrability of a phase slice refers to unweighted Lebesgue measure on $X$. Weak relative compactness means compactness of the closure in the weak topology.

For any finite nonzero velocity measure, the same time-constant family has locally integrable slices and a uniform bound on their weighted square integrals at positive times. The transformed family over $0<\varepsilon\le1$ fails to have compact weak closure in $L^1$ on the fixed box, with the failure witnessed along parameters tending to $1$. For nonnegative velocity weights with $0<\int M(v)\,dv<\infty$, including the Gaussian in the problem, restriction to the box shows that time continuity and the uniform bound alone are insufficient in the source space. The problem raises the possible role of the article’s equation without specifying it.

**Counterexample.** For every finite measure $\nu$ on $\mathbb R^3_v$ with $\nu(\mathbb R^3_v)>0$, there are a function $\phi\colon\mathbb R\times\mathbb R\times X\to\mathbb R$ and a real $C>0$ with the following properties. For every $\varepsilon\in(0,1]$ and $t\in\mathbb R$, the slice $\phi_\varepsilon(t,\cdot)$ is locally integrable and satisfies $\phi_\varepsilon(t,z)=\phi_\varepsilon(0,z)$ for all $z\in X$. For every $\varepsilon\in(0,1]$ and $t>0$,
$$
\phi_\varepsilon(t,\cdot)\in L^2(\lambda_\nu),
\qquad
\int_X \phi_\varepsilon(t,z)^2\,d\lambda_\nu(z)<C.
$$
There is a map $F\colon\mathbb R\to L^1(\mu_\nu)$ such that, for every $\varepsilon\in(0,1]$, the class $F(\varepsilon)$ is represented $\mu_\nu$-almost everywhere by $(t,z)\mapsto 2\phi_\varepsilon(t,z)+\varepsilon\phi_\varepsilon(t,z)^2$. The weak closure of $F((0,1])$ in $L^1(\mu_\nu)$ is noncompact.

## Proof

### Construction and integrability

Put $m=\nu(\mathbb R^3_v)$, viewed as a positive finite real number. For $r\in\mathbb R$, set
$$
S(r)=(r^2,2r^2]\times(0,1]^2\times\mathbb R^3_v,
\qquad T(r)=\mathbb R\times S(r).
$$
These slabs are measurable products. With $r=1-\varepsilon$, define
$$
\phi_\varepsilon(t,z)=r^{-1}\mathbf 1_{S(r)}(z),
$$
using the Lean convention $0^{-1}=0$. This defines $\phi$ for all real parameters and times. The slice is independent of $t$ and is a constant multiple of an indicator, hence locally integrable because compact sets have finite unweighted Lebesgue measure. Its time dependence in unweighted local $L^1$ is therefore continuous.

By the product measure formula and the lengths of the spatial intervals,
$$
\lambda_\nu(S(r))=(2r^2-r^2)\cdot 1\cdot 1\cdot m=r^2m.
$$
Thus the measurable slice belongs to $L^2(\lambda_\nu)$, since it is constant on a set of finite measure and vanishes elsewhere. Its square integral is $(r^{-1})^2r^2m=m$ if $r\ne0$, and is zero if $r=0$, when the slab is empty. The choice $C=m+1$ gives the strict uniform bound.

On $T(r)$ the transform has value
$$
H(\varepsilon)=2r^{-1}+\varepsilon(r^{-1})^2,
$$
and off $T(r)$ both terms vanish. The box measure has total mass $m$, since its time and position intervals have length one. The measurable function $H(\varepsilon)\mathbf 1_{T(r)}$ is therefore integrable for every real $\varepsilon$. Define $F(\varepsilon)$ to be its $L^1(\mu_\nu)$ class with the weak topology. Passing to the class preserves the function almost everywhere, giving the required agreement.

### Disjoint slabs with a fixed lower bound on mass

For $n\in\mathbb N$ starting at zero, put $r_n=2^{-(n+1)}$, $\varepsilon_n=1-r_n$, and $T_n=T(r_n)$. The scales are positive, start at $1/2$, and halve at each step. Hence $1/2\le\varepsilon_n<1$. If $i<j$, then $r_j\le r_i/2$, so $2r_j^2\le r_i^2/2\le r_i^2$. The first spatial interval of $T_j$ ends at or below the excluded lower endpoint of the corresponding interval of $T_i$. This proves pairwise disjointness.

Since $r_n^2\le (1/2)^2\le 1/2$, the interval $(r_n^2,2r_n^2]$ lies in $(0,1]$. Thus $\mu_\nu(T_n)=r_n^2m$ by the same product calculation, with a time factor of one from $(1,2]$. Lean verifies the identities $2-1=1$ and $r_0=1/2$ and the inequalities $0<1/2$ and $(1/2)^2\le1/2$ over the reals by exact arithmetic.

Let $U=\bigcup_{n\ge0}T_n$ and $u_n=F(\varepsilon_n)$. Integrals of an $L^1$ class over a measurable set use any representative. Each $u_n$ vanishes off $T_n$ almost everywhere, so its integral on $T_i$ is zero for $i\ne n$. Its integral over $U$ is
$$
\int_U u_n\,d\mu_\nu
=r_n^2m\left(2r_n^{-1}+\varepsilon_n r_n^{-2}\right)
=m(2r_n+\varepsilon_n)\ge m/2.
$$
Here $r_n>0$ justifies cancellation, and $\varepsilon_n\ge1/2$ supplies the uniform positive lower bound.

### The compactness obstruction

For each measurable set $A$, integration over $A$ defines a continuous linear functional on normed $L^1(\mu_\nu)$. Linearity follows from integrability and linearity of the integral, and
$$
\left|\int_A f\,d\mu_\nu\right|
\le\int_A |f|\,d\mu_\nu\le \|f\|_1.
$$
By the definition of the weak topology, this functional is also weakly continuous.

Suppose the weak closure $K$ of $F((0,1])$ were compact. For each $N\in\mathbb N$, the weak closure of the tail $\{u_n:n\ge N\}$ is a nonempty closed subset of $K$. These tail closures are nested and therefore have the finite intersection property. Compactness gives a point $f$ in every tail closure.

The condition $\int_U f\,d\mu_\nu\ge m/2$ defines a weakly closed set by continuity of the integral. It holds on the whole sequence and hence at $f$. For each $i$, the condition $\int_{T_i} f\,d\mu_\nu=0$ also defines a weakly closed set. It holds throughout the tail starting at $i+1$ and hence at $f$. Since $f$ is integrable and the $T_i$ are measurable and pairwise disjoint, countable additivity of the integral over disjoint sets now gives
$$
\int_U f\,d\mu_\nu
=\sum_{i\ge0}\int_{T_i}f\,d\mu_\nu=0.
$$
This contradicts $m/2>0$ and proves the asserted noncompactness.

For the source problem, take $\nu=M(v)\,dv$ with $M\ge0$ and $0<\int M(v)\,dv<\infty$. Each transform belongs to the source local space because its velocity $L^1(\nu)$ norm at every $(t,x)$ is bounded by $|H(\varepsilon)|m$ for fixed $\varepsilon$. Restriction to the box is a continuous linear map into $L^1(\mu_\nu)$ because the norm of the restriction is bounded by the local seminorm on $[1,2]\times[0,1]^3$. It is therefore weakly continuous, since each continuous linear functional on the target pulls back to one on the local space. If the transformed family had compact weak closure in the local space, restriction would put the box family in a compact subset of weak $L^1(\mu_\nu)$. Continuous linear functionals separate points, so that topology is Hausdorff and the compact subset is closed. The box family’s weak closure would then be a closed subset of a compact set, contrary to the checked conclusion.

## Lean statements

- `OMA.S_mo_145742.main` states the counterexample. In the same namespace, `phaseMeasure` and `boxMeasure` define the two measures, `transformed` gives the quadratic expression, and `weakToL1` identifies an element of the weak space with its underlying $L^1$ class. [Lean statement](statement.lean)
- `OMA.solution` has the same type as `OMA.S_mo_145742.main` and proves it. The auxiliary declarations below are in `OMA.Mo145742`. [Lean proof](proof.lean)
- `slab`, `timeSlab`, `measurableSlab`, and `measurableTimeSlab` define the two slabs and establish their measurability. `phaseSlab` and `boxSlab` compute their measures, with the box formula requiring $r^2\le1/2$. `prodUniv` evaluates the total mass of a product, and `boxFinite` establishes finiteness of the box measure.
- `spike` defines the family and `height` gives the value of its transform on the slab. `transformSpike` identifies the transform with the corresponding indicator multiple, and `spikeSq` bounds the square integral by $m$.
- `scale` defines $r_n$. `scalePos`, `scaleSucc`, `scaleAnti`, and `scaleLe` give positivity, halving, monotonicity, and the bound $r_n\le1/2$. `slabsDisjoint` proves pairwise disjointness of the resulting time slabs.
- `integrableLp` gives integrability of $L^1$ representatives. `setIntegralCLM` defines the continuous linear integral over a set, and `weakIntegral` and `continuousWeakIntegral` give its weak-space form and continuity. `noCompactSlabs` proves that a closed set containing a sequence with uniformly positive integral on a disjoint union and zero integral on each other member’s slab cannot be compact.

## References

[Source problem](<https://mathoverflow.net/questions/145742>) — TZakrevskiy  
Formal statement — credited to @marcusbuffett
