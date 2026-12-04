# Counterexample to reparametrization by a strictly increasing homeomorphism for regular continuous real-valued paths on $[0,1]$ with matching endpoints, images, fiber cardinalities, and ordered pairs of visits

## Source and exact scope

Tom Collinge’s MathOverflow problem asks when two paths into a Hausdorff space trace the same curve. The source excerpt explains that simple paths with a common image and matching endpoints are related by a homeomorphism of the time interval, then asks what should count as the same curve for regular paths, which can revisit a point. [MathOverflow problem](https://mathoverflow.net/questions/343762)

The upstream Lean statement (statement credited to @marcusbuffett, commit `a8207d39a6d9db03c45159aa2064a6146d182f34`) formulates the counterexample to the ordered-pair criterion.

Write $I=[0,1]$ with its usual order and topology. The counterexample gives two continuous real-valued paths that vary on every closed subinterval of positive length. They start at the same value, finish at the same value, and trace the same set of values. At every real level there is a one-to-one matching of their visit times. Every pair of values encountered at two strictly increasing times on either path can also be encountered at two strictly increasing times on the other, including two visits to the same value. Even with this agreement, there is no strictly increasing homeomorphism of the time interval that makes the paths coincide. This is a supporting result about a specific criterion for the source problem.

**Counterexample.** There exist continuous maps $p,q:I\to\mathbb R$ such that each is nonconstant on every closed subinterval of positive length and
$$
p(0)=q(0),\qquad p(1)=q(1),\qquad p(I)=q(I).
$$
For each $y\in\mathbb R$ there is a bijection between $\{t\in I:p(t)=y\}$ and $\{t\in I:q(t)=y\}$. For every $a,b\in I$ with $a<b$, there exist $c<d$ in $I$ with $q(c)=p(a)$ and $q(d)=p(b)$, and there exist $u<v$ in $I$ with $p(u)=q(a)$ and $p(v)=q(b)$. There is no strictly increasing homeomorphism $e:I\to I$ with $p(t)=q(e(t))$ for every $t\in I$.

## Proof

### Construction and regularity

Define
$$
p(t)=\max\{\min\{4t,2-4t\},\min\{8t-4,8-8t\}\},
\qquad q(t)=p(1-t).
$$
The minimum and maximum of two continuous real-valued functions are continuous, so the affine functions in the formula give a continuous $p$. Reflection $s(t)=1-t$ is a continuous self-map of $I$, so $q=p\circ s$ is continuous.

The two minima change branches at $1/4$ and $3/4$, respectively, by comparing their affine terms. On $[0,1/4]$ the second minimum is at most $8t-4\le 4t$. On $[1/4,1/2]$ it is at most $8t-4\le 2-4t$. On $[1/2,3/4]$ the first minimum is at most $2-4t\le 8t-4$. On $[3/4,1]$ it is at most $2-4t\le 8-8t$. Thus on the four closed intervals in order the formula for $p$ is
$$
p(t)=
\begin{cases}
4t & 0\le t\le 1/4,\\
2-4t & 1/4\le t\le 1/2,\\
8t-4 & 1/2\le t\le 3/4,\\
8-8t & 3/4\le t\le 1.
\end{cases}
$$

To prove regularity of $p$, fix $a<b$ in $I$. Let $r$ be the first of $1/4,1/2,3/4,1$ strictly greater than $a$. Such an $r$ exists since $a<b\le 1$. The density of the real order gives a $c$ strictly between $a$ and $\min(b,r)$. Then $c\in[a,b]$, and $a,c$ lie on a common affine piece with slope in $\{4,-4,8,-8\}$. Each slope is nonzero, so $p(c)-p(a)$ is a nonzero multiple of $c-a$.

For $q$, fix $a<b$. If $q(b)\ne q(a)$, the point $b$ witnesses regularity on $[a,b]$. Otherwise apply regularity of $p$ on $[s(b),s(a)]$, whose endpoints are strictly ordered because reflection reverses order. There is a $c$ in that interval with $p(c)\ne p(s(b))$. Reflecting gives $s(c)\in[a,b]$ and $q(s(c))=p(c)\ne q(b)=q(a)$, using $s(s(c))=c$.

### Endpoints, image, and fibers

The formulas give $p(0)=p(1)=0$, so reflection yields $q(0)=q(1)=0$. Every value $p(t)$ is also $q(s(t))$, and every value $q(t)$ is $p(s(t))$. Hence the images are equal. For any real $y$, reflection sends each time in the $p$-fiber over $y$ to a time in the $q$-fiber over $y$ and sends each time in the $q$-fiber back to the $p$-fiber. Its square is the identity, so these maps are inverse bijections, including when both fibers are empty.

### Ordered visits

The first two affine pieces take values between $0$ and $1$. The third increases from $0$ to $2$, and the fourth decreases from $2$ to $0$. Consequently $0\le p(t)\le 2$, and $p(t)=2$ only at $t=3/4$. For distinct times $a,b$ this gives $p(a)+p(b)<4$, since equality would require both times to be $3/4$.

For any $x,y\in[0,2]$ with $x+y<4$, set
$$
c=1/2+x/8,\qquad d=1-y/8.
$$
The bounds on $x$ put $c$ in $[1/2,3/4]$, and the bounds on $y$ put $d$ in $[3/4,1]$. The sum inequality gives $c<d$. Substituting into the corresponding affine formulas yields $p(c)=x$ and $p(d)=y$.

Now fix $a<b$. To match the visits of $p$ in $q$, apply the preceding construction with $x=p(b)$ and $y=p(a)$. These values meet the bounds and the strict sum condition because $a$ and $b$ are distinct. The resulting $c<d$ give $s(d)<s(c)$, with $q(s(d))=p(a)$ and $q(s(c))=p(b)$. To match the visits of $q$ in $p$, use $x=p(s(a))=q(a)$ and $y=p(s(b))=q(b)$. The reflected times are distinct, so the same bounds and strict sum condition apply. The resulting $c<d$ visit $q(a)$ and $q(b)$ in $p$ in that order.

### Obstruction to increasing reparametrization

The only zero of $p$ in $(0,1)$ is $m=1/2$. Indeed, the first piece vanishes only at $0$, the second and third at their common endpoint $1/2$, and the fourth only at $1$. The unique time at height $2$ is $k=3/4$.

Suppose a strictly increasing homeomorphism $e:I\to I$ satisfies $p(t)=q(e(t))$ for every $t\in I$. Since $0<m<1$, strict increase gives $0\le e(0)<e(m)<e(1)\le 1$. Thus $1-e(m)$ is in $(0,1)$, where $p(1-e(m))=p(m)=0$ forces $1-e(m)=1/2$. Likewise $p(1-e(k))=p(k)=2$ forces $1-e(k)=3/4$. It follows that $e(m)=1/2$ and $e(k)=1/4$, contradicting $e(m)<e(k)$.

For the endpoints and the two distinguished times in the obstruction, Lean normalizes rational arithmetic in $\mathbb R$ using the affine formulas at $t=0,1/2,3/4,1$. The corresponding values of $p$ are $0,0,2,0$.

## Lean statements

- `OMA.S_mo_343762.RegularPath` requires a witness $c\in[a,b]$ with $p(c)\ne p(a)$ whenever $a<b$ in $I$. This is equivalent to nonconstancy on every closed subinterval of positive length.
- `OMA.S_mo_343762.OrderedVisits` requires $q$ to realize every pair of values taken at strictly increasing times by $p$, also at strictly increasing times.
- `OMA.S_mo_343762.main` states the existence of the two continuous paths with all the properties in the counterexample. [Lean statement](statement.lean)
- In `OMA.P_mo_343762`, `hills` is the maximum of the two minima, and `forward` and `backward` are the continuous paths $p$ and $q$. The lemmas `hills_first`, `hills_second`, `hills_third`, and `hills_fourth` give the affine formulas, and `hills_cases` collects them.
- `regular_forward` and `regular_backward` prove regularity using `exists_ne_of_affine` for the nonzero-slope pieces and `symm_lt_symm` for order reversal. `forward_fiber_equiv` gives the bijection by reflection for each real level.
- `forward_bounds`, `forward_peak`, and `forward_zero` give the range bounds, the unique time at height $2$, and the unique interior zero. `forward_pair_lt` bounds the sum at distinct times, and `forward_visits` constructs visits with prescribed values under that bound. `forward_to_backward` and `backward_to_forward` establish the two ordered-visit conditions.
- `no_increasing_reparam` rules out a strictly increasing homeomorphism by comparing the interior zero and the peak. `OMA.solution` proves the type of `OMA.S_mo_343762.main`, assembling the lemmas and proving the matching endpoints and image directly. [Lean proof](proof.lean)

## References

[Source problem](<https://mathoverflow.net/questions/343762>) — Tom Collinge  
Formal statement — credited to @marcusbuffett
