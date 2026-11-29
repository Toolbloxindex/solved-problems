# The far-end insertion denominator for Jacobi–Stirling descent polynomials

Use the reduced Ma–Wang polynomials and write
$`D_L f=(1+Lx)f+x(1-x)f'`$,
$`H_n=D_{3n-3}A_{n-1,0}`$, and $`P_n=A_{n,0}=D_{3n-2}H_n`$.
Compactify a polynomial of degree $`d`$ by multiplying
$`f(-t/(1-t))`$ by $`(1-t)^d`$.
Let $`s`$ run over the compact roots of $`H_n`$, and let $`t`$
be a compact root of $`P_n`$. Set $`u=1-t`$ and

```math
D_t=3n-1+\sum_s\frac{s(1-s)}{(t-s)^2}.
```

For every sequence of such poles with $`u\to0`$ and
$`n\sqrt u\to\infty`$, we prove $`uD_t/n^2\to1`$.
This is an auxiliary statement for the sufficient four-deletion
comparison in Ma–Wang Remark 1.
[Ma–Wang](https://arxiv.org/html/2610.03111v1#S4)

## Literal chain and the two comparators

In degree order the compact chain starts at $`Q_0=1`$ and uses
$`T_{\kappa_d}=(1-\kappa_dt)+t(1-t)\partial_t`$, where
$`\kappa_d=\lfloor(d+1)/2\rfloor+2`$.
Direct substitution in $`D_L`$ gives $`\kappa=L+1-d`$.
At the next root the equation is
$`\sum_s(t-s)^{-1}+t^{-1}-(\kappa-1)/(1-t)=0`$.
It is strictly decreasing between its poles at the input roots
and at 0 and 1. Thus roots are simple and each open gap has one.

Let $`P_d^b`$ be the chain with parameter $`d/2+b`$.
Implicit differentiation shows that an output root increases
with each input root and decreases with the parameter.
So the two chains $`b=5/2`$ and $`b=2`$ bound the literal
chain by root ordinal. They also alternate. In fact, for
the lower and upper chains $`Q,P`$, normalize their leading
coefficients to agree in sign. The inductive alternating
order gives $`R=P/Q=C-\sum_s\beta_s/(t-s)`$ with
$`C>0,\beta_s>0`$, and $`R(1)>0`$. At an outgoing lower root
the quotient of $`T_{\kappa-\delta}P`$ by $`tQ`$, where
$`\delta=1/2`$, is

```math
(1-t)R'+\delta R=\delta R(1)+
 \sum_s\frac{\beta_s(1-t)}{(t-s)^2}
 \left(1-\delta\frac{t-s}{1-s}\right)>0.
```

The derivative of $`T_\kappa Q/Q`$ is negative there.
The outgoing ratio thus has negative residues, giving the same
alternating order, starting with the empty sums at degree zero.

## The exterior inverse and the coefficient integral

Put $`U=(1-t)^{-1/2}`$,
$`w=2U+\log((U-1)/(U+1))`$ on the real branch $`U>1`$, and
$`\Phi=1/2+\arctan(w/\pi)/\pi`$.
Then $`dw/dt=1/[t(1-t)^{3/2}]`$. The product rule, using
$`h_b=(U^2-1)/U^{2b}=t(1-t)^{b-1}`$, gives

```math
h_b(w)(1-t)^{d/2}P_d^b(t)=h_b^{(d)}(w).
```

On the upper-right $`U`$ quadrant choose the logarithm with
argument in $`(0,\pi)`$. Its boundary $`U>1`$ maps to the real
axis, $`0<U<1`$ maps to the leftward ray from $`i\pi`$, and
$`U=iB`$, $`B>0`$, maps to $`i(\pi+2(B-\arctan B))`$.
The inverse exists on the upper half-plane with the closed
upper-left quadrant based at $`i\pi`$ removed. One way to see
this is to apply the argument principle to the quadrant cut
off by a large circle and small indents at 0 and 1. The large
arc is $`2U+O(1/U)`$, the indent at 0 shrinks to $`i\pi`$,
and the indent at 1 joins the two left boundary rays at
real part $`2+\log(\epsilon/2)+O(\epsilon)`$.
The resulting winding number is one inside the indicated
image and zero outside. The derivative $`2U^2/(U^2-1)`$
is nonzero in the quadrant. Conjugation and extension over the
positive real axis give the inverse in the right half-plane.

At $`w_+=i\pi`$, $`w-w_+=-2U^3/3+O(U^5)`$.
The local inverse is an odd analytic power series in
$`(3/2)^{1/3}e^{i\pi/3}(w-w_+)^{1/3}`$, with the principal
argument of $`w-w_+`$. It agrees with the quadrant branch
below the cusp and has a horizontal left cut. Thus for
$`p=2b/3`$ the leading term of $`h_b`$ is
$`-(3/2)^{-p}e^{-i\pi p}(w-w_+)^{-p}`$, with error
$`O(|w-w_+|^{-p+2/3})`$. The lower expansion is conjugate.

An exterior inverse exists by inverting $`1/w`$ as an analytic
function of $`1/U`$ at zero. It agrees with the right inverse
on their connected overlap and is $`U(w)=w/2+O(1/w)`$.
At bounded points of the imaginary axis away from the cusps,
the inverse extends locally by the nonzero forward derivative.
For points above the upper cusp, use the boundary value $`iB`$
from the displayed ray. Local uniqueness glues these extensions
on overlaps with the right half-plane. Compactness between the
cusp disks and the exterior region gives a fixed left strip
off the two horizontal cuts. On the exterior region
$`h_b=O(|w|^{2-2b})`$.

Take $`Z=X+i\eta`$, $`X\to\infty`$, $`X=o(d)`$, and
$`|\eta|\le C_0X^2/d`$ for any fixed $`C_0`$.
Let $`\vartheta=\arg Z`$. Subtract the two leading cusp
powers and deform the coefficient integral to the line
$`w=e^{i\vartheta}(-c+is)`$ with fixed small $`c>0`$,
and the two horizontal slits from their cusps to the line.
Close to the right and let the closing radius tend to infinity.
The bounded region of the deformation stays in the strip and
slit neighborhoods since $`\vartheta=o(1)`$. The unbounded
region lies in the exterior branch. The closing arc vanishes
by the decay of $`h_b`$ and of the subtracted powers.

Write $`R_\pm=|Z\mp i\pi|`$ and $`R_*=\sqrt{R_+R_-}`$.
Then $`R_*=|Z|+o(1)`$ and
$`\log(R_+/R_-)=O(|\eta|/X^2)=O(1/d)`$.
The remainder on the line has uniformly bounded integral
of its absolute value, since the line stays away from the
cusps and its tails decay at least as $`|s|^{-p}`$, $`p>1`$.
Also $`|w-Z|^2=(|Z|+c)^2+s^2`$, so the line contribution
relative to $`R_*^{-d-p}d^{p-1}`$ is
$`O((X/d)^{p-1}e^{-c'd/X})`$.
On $`w=\pm i\pi-\xi`$, the squared distance increases from
$`R_\pm^2`$ by $`2X\xi+\xi^2`$.
Round each cusp at radius $`X/d`$. The cut lengths tend
to $`c`$. The cuts and endpoint circles give
$`O(R_\pm^{-d-1}(X/d)^{1-p+2/3})`$, by integrating
$`\xi^{-p+2/3}e^{-c'd\xi/X}`$ starting at $`X/d`$.
Thus the relative error is $`O((X/d)^{2/3})`$.
The two exact binomial coefficients yield the leading cosine
$`\cos(\pi(d+p)\Phi(Z))`$, with analytic common amplitude
$`-2(3/2)^{-p}(p)_d(Z^2+\pi^2)^{-(d+p)/2}/d!`$.
The phase follows by evaluating the upper term on the real
axis and continuing the identity to the phase disks.

The disk of radius $`1/10`$ in the coordinate
$`(d+p)\Phi(Z)-j-1/2`$ has center displacement $`O(X^2/d)`$,
by the local inverse tangent formula. On its boundary the cosine
has a fixed positive modulus lower bound. Rouché gives
one zero per disk, which is real by conjugation, and the
real estimate excludes other roots on the collar.
Thus the comparator zeros have phase errors $`o(1)`$ in
units of $`1/d`$ on every moving collar with $`w=o(d)`$.
In increasing phase order, the upper comparator grid lies
between the lower grid and its next point, at margins tending
to $`1/3`$ and $`2/3`$ in those units. Exact alternation
matches their local labels. Consequently the literal chain
has bounded phase errors and gaps bounded below in those
units. A common integer shift of the labels is immaterial.

## Exterior control for the unmatched poles

For the old polynomial $`H_n`$, its reciprocal $`H_n^*`$
satisfies

```math
[y^j]\frac{H_n^*(y)}{(1-y)^{3n-1}}
   =(n+j)((n-1+j)!)^2 e_j(h^{-2}:1\le h\le n-1+j).
```

This is the backward Jacobi–Stirling identity applied to
the undeleted polynomial with one insertion. The insertion
multiplies the source series coefficient by its index. The
backward identity follows by binomial reciprocity from
$`f_r(-M)=(-1)^r e_r(h^2:1\le h<M)`$.
[Backward identity and reciprocal normalization](https://github.com/Toolbloxindex/solved-problems/tree/v1.20.0/results/gessel-lin-zeng-four-deletions-endpoints)

For $`y\to0`$ and $`V=n\sqrt y\to\infty`$, the mean index
in this positive series at $`y`$ is $`O(V)`$.
Indeed for $`m=j+1,\ N=n-1+j`$ the adjacent weight ratio is
$`(n+j+1)(n+j)y(e_m/e_{m-1}+1/(n+j)^2)`$.
Summing the contribution of labels above $`\lfloor m/2\rfloor`$
first gives $`e_m/e_{m-1}\le5/m^2`$: every $`m`$-set
has at least $`m-\lfloor m/2\rfloor`$ such labels, and
the sum of the remaining available weights is at most
$`1/\lfloor m/2\rfloor`$ for $`m\ge2`$. At $`m=1`$
the total weight is at most two.
For $`m\ge8V`$ the weight ratio is at most $`1/4`$
eventually, uniformly in $`m`$. The sum of the upper
tail weighted by its index, divided by the weight at
the first tail index, is $`O(V)`$. The lower part has
indices $`O(V)`$, proving the mean bound.

With $`y=w/(1+w)`$, logarithmic differentiation expresses
this mean as $`(3n-1)w+w((1+w)\sum_s(1+w-s)^{-1}-d)`$.
In particular $`\sum_s(w+1-s)^{-1}=O(n/\sqrt w)`$
when $`w\to0,\ n\sqrt w\to\infty`$. This gives
$`O(n\sqrt w)`$ old poles with $`1-s\le w`$.

## Signed reciprocal sum and derivative

Put $`v=u/t`$ and let $`v_\ell`$ be the old reciprocal poles
in increasing order. The reversed insertion quotient is

```math
F(v)=n-(d+1)v+(1+v)\sum_\ell\frac{v}{v-v_\ell}.
```

The compact quotient equals $`-tF(v)`$, so at its root
$`uD_t=-vF'(v)`$. The preceding local mesh applies because
$`w\asymp u^{-1/2}=o(d)`$.
For every fixed relative width, collars on both sides of the
outgoing pole contain old poles by their phase counts. Thus the
old pole immediately to its right has asymptotically the same scale. Call it $`v_j`$.

For $`v=v_j(1-\lambda/n)`$, $`1/2\le\lambda\le2`$, set
$`q=1-\Phi`$ and $`m=dq(v_j)\asymp n\sqrt u=o(n)`$.
On relative collars $`(\log v)'(q)\asymp1/q`$ and
$`(\log v)''(q)=O(q^{-2})`$ by the displayed phase map.
The paired log differences at labels $`j\pm k`$ are
$`\pm k(\log v)'(q)/d+O(1/m+k^2/m^2)`$ for $`k\le c_0m`$.
The lower phase spacing controls the finitely many smallest
$`k`$. For larger $`k`$, the opposite linear terms cancel in
the reciprocal sum up to $`O(m/k^2+1)`$, using
$`(1-e^z)^{-1}=-1/z+O(1)`$.
The square sum on the collar is $`O(m^2)`$.
Outside the matched range the lower mesh gives a fixed
relative exclusion width. Below the band there are $`O(m)`$
bounded terms. Above the band the terms are
$`O(v/v_\ell)`$, whose sum is $`O(m)`$ by the exterior
resolvent. Their square sum is also $`O(m)`$.
Thus all regular terms sum to $`o(n)`$, with square sum
$`o(n^2)`$.

At the two test values $`\lambda=1/2,2`$,
$`F(v)/n=1-1/\lambda+o(1)`$.
There is one outgoing root between them by strict interlacing,
and at its zero the paired summand is $`-(1+o(1))n`$.
Writing $`B_\ell=v/(v-v_\ell)`$, differentiation gives

```math
-vF'=(d+1)v-v\sum_\ell B_\ell
        +(1+v)\sum_\ell(B_\ell^2-B_\ell).
```

The paired square supplies $`(1+o(1))n^2`$, and the other terms
are $`o(n^2)`$. This proves the stated denominator asymptotic.
