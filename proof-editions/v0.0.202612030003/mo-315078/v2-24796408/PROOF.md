# The parameter $-2$ is a counterexample to the Mandelbrot set’s weak self-similarity

## Source and exact scope

The 2018 MathOverflow problem asks for an exact comparison of patches of the Mandelbrot set under similarities of the plane. Write $M=\{c\in\mathbb C:(f_c^n(0))_{n\ge0}\text{ is bounded}\}$, where $f_c(z)=z^2+c$. Balls are open. Similarities are bijections of the plane scaling all distances by a positive constant, with either orientation allowed. [MathOverflow 315078](https://mathoverflow.net/questions/315078)

**Counterexample.** The point $-2\in M$ has no threshold $\delta>0$ such that for every $0<r\le\delta$ there are $y\in M$, $R\ge\delta$ and a plane similarity $s$ satisfying
$$
s(M\cap B(y,R))=M\cap B(-2,r).
$$
Thus the universal weak self-similarity claim is false.

## Proof

### Escape and interior points

Write $P_n(c)=f_c^n(0)$. If some orbit value has modulus greater than two, choose such a value of modulus $a$ also satisfying $a\ge |c|$: take the first iterate if $|c|>2$. Thereafter a value of modulus $b\ge a$ has successor of modulus at least $b^2-|c|\ge b+a(a-2)$. The orbit is unbounded. Hence $M=\bigcap_n\{c:|P_n(c)|\le2\}$, which is closed by continuity of the iterates and contained in $|c|\le2$ by the first iterate. It is compact. At $-2$ the orbit is $0,-2,2,2,\ldots$.

If $P_N(c)=0$ for some $N>0$, then $c$ is interior to $M$. The expression $f_u^N(z)-f_u^N(0)$ factors as $z^2 H(u,z)$ with $H$ a polynomial, by repeated use of the difference of two squares. Bound $|H|$ by $B$ on a small neighborhood of $(c,0)$ and choose a disk of radius $0<\rho\le1$ so small that $B\rho\le1/2$. For nearby $u$, continuity gives $|f_u^N(0)|<\rho/2$. Thus $f_u^N$ maps the closed $\rho$-disk into itself. The orbit at times $jN$ stays bounded, and the escape bound shows that the full orbit is bounded. This proves interior membership.

### The rescaled orbit limit

Let $r_n=(3/8)4^{-n}$, $c_n(z)=-2-r_n z^2$, and $S(z)=e^z+e^{-z}$. The relation $S(2z)=S(z)^2-2$ follows by expansion. The checked estimate is
$$
|P_{n+2}(c_n(z))-S(z)|\le 5(3/4)^n
\qquad (|z|\le1/16).
$$
For the estimate put $t=2^{-n}z$, $d=-(3/8)t^2$, $u_j=P_{j+2}(-2+d)-(2-d/3)$ and $v_j=S(2^j t)-2$. The exponential series gives $|S(w)-2|\le2|w|^2$ and $|S(w)-2-w^2|\le |w|^3$ for $|w|\le1$. For the first bound, the tails from degree two of $e^w$ and $e^{-w}$ are each at most $|w|^2$, since the term ratio after degree two is at most $1/3$. For the second, the tails from degree three are each at most $|w|^3/3$, using a ratio at most $1/4$. The odd linear terms cancel.

Direct substitution gives $u_0-v_0=d^2-(S(t)-2-t^2)$ and
$$
u_{j+1}-v_{j+1}
=(4+u_j+v_j-2d/3)(u_j-v_j)-(2d/3)v_j+d^2/9.
$$
It follows by induction that $|u_j-v_j|\le4\cdot6^j|t|^3$ for $0\le j\le n$. For the base case use the cubic tail and $|d|=(3/8)|t|^2$. For the step, $2^j|t|\le1/16$ gives $|v_j|\le2\cdot4^j|t|^2\le1/4$ and $6^j|t|^3\le(2^j|t|)^3$, so the inductive bound gives $|u_j|\le1/2$. The multiplier in parentheses has modulus at most five. The remaining terms have modulus at most $(4^j/2+1/64)|t|^4\le6^j|t|^3$. Together these are at most $4\cdot6^{j+1}|t|^3$. At $j=n$, add $|d|/3$ to the error estimate and use $6^n|t|^3=(3/4)^n|z|^3$ to obtain the displayed estimate. Lean checked the numerical constants and polynomial identities in this calculation.

More generally, if $m\to\infty$ and $z_m\to z$, then for each fixed $j\ge0$,
$$
P_{m+2+j}(c_m(z_m))\longrightarrow S(2^jz).
$$
Choose a fixed $k$ with $|2^{-k}z|<1/16$. The identity $c_m(z_m)=c_{m-k}(2^{-k}z_m)$ reduces the first $m-k+2$ iterates to the estimate. The remaining $k+j$ iterates converge by continuity to iterates of $w\mapsto w^2-2$, and the doubling identity gives the limit.

### The normalized patches flatten and approach every point of a segment

Normalize $c$ by $g_n(c)=(c+2)/r_n$. Suppose points in the closed normalized unit disk come from $c_m\in M$ at indices tending to infinity and converge to $a$. Choose square roots $z_m$ with $-z_m^2=g_m(c_m)$. They have modulus at most one, so along a subsequence $z_m\to z$, with $a=-z^2$. The orbit bound and the limit show $|S(2^jz)|\le2$ for all $j$. If $\operatorname{Re}z\ne0$, evenness of $S$ and $|e^w+e^{-w}|\ge e^{\operatorname{Re}w}-e^{-\operatorname{Re}w}$ make these values unbounded. Thus $z$ is purely imaginary and $a\in[0,1]$. Compactness of the closed normalized unit disk now shows that the imaginary parts on $g_n(M\cap B(-2,r_n))$ tend to zero uniformly. Otherwise a sequence a fixed positive distance from the real axis would have a convergent subsequence contradicting the limit description.

For each $b\in[0,1]$ and each tolerance, the normalized patches eventually contain an interior point within that tolerance of $b$. Choose an interval strictly inside $(0,1)$ close enough to $\sqrt b$ that every square of a number in the interval approximates $b$ to that tolerance. For some sufficiently large fixed $k$, the function $\cos(2^k x)$ takes values $1$ and $-1$ in this interval in that order. Indeed its period becomes arbitrarily small: take the first multiple of the period past the left endpoint and then add half a period. The rescaled orbit limit at these two $x$ values, with $z=ix$, gives limits $2$ and $-2$. The parameters $c_n(ix)$ and their orbits are real. For all sufficiently large $n$, continuity in $x$ gives an $x$ in this interval with parameter $c_n(ix)$ for which $P_{n+2+k}(c_n(ix))=0$. This is an interior point by the first part, and its normalized coordinate is $x^2$ in $(0,1)$.

### Similarities contradict the flattening

Suppose a threshold $\delta$ existed at $-2$. For all sufficiently large $n$, take preimage patches $M\cap B(y_n,R_n)$ with $R_n\ge\delta$ and similarities $s_n$. The composed maps $g_n\circ s_n$ have distance ratios $q_n>0$. The normalized image contains zero and eventually a point within $1/4$ of $1/2$. Their distance is greater than $1/4$ and the preimages are in $M$, whose diameter is at most four. Hence eventually $q_n\ge1/16$.

Pass to a subsequence on which $y_n\to y$ and $g_n(s_n(y_n))\to b$, using compactness of $M$ and the closed normalized unit disk. By the limit description $b\in[0,1]$. For sufficiently large $n$ on this subsequence there is an interior point of the target patch with normalized coordinate within $\delta/256$ of $b$, and $g_n(s_n(y_n))$ is also within $\delta/256$ of $b$. The preimage of that point lies at distance less than $\delta/8$ from $y_n$ by the ratio bound. It is interior to $M$, since a sufficiently small open neighborhood in the target patch pulls back to an open subset of the source patch. Taking $y_n$ within $\delta/4$ of $y$ gives an interior point in $B(y,\delta/2)$.

The open set $\operatorname{int}(M)\cap B(y,\delta/2)$ therefore contains three noncollinear points. Let $L>0$ be the least of the three triangle-inequality slacks for their mutual distances. The three points are in $B(y_n,R_n)$ for all sufficiently large subsequence indices. Their normalized images have all three slacks at least $L/16$. On the other hand, eventually their imaginary parts have absolute value less than $L/128$. For three points with imaginary parts bounded by $e$, the triangle slack through the point with middle real coordinate is less than $4e$: their real distances add exactly, while each of the two distances through the middle point exceeds the corresponding real distance by less than $2e$. Taking $e=L/128$ contradicts the lower bound $L/16$. This rules out the threshold.

## Lean statements

`OMA.S_mo_315078.main` states weak self-similarity. In `OMA.Mandelbrot315078`, `scaling_estimate` and `scaling_limit` give the orbit asymptotics, `normalized_limit` and `flattening` constrain the normalized patches, and `approx_centers` supplies interior points. `OMA.disproof` combines these with the triangle argument at $-2$. [Statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-315078/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030020/results/mo-315078/proof.lean)
