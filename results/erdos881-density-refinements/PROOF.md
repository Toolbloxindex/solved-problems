# Quantitative deletion from dense additive bases

## Statement

Erdős Problem 881 asks whether an asymptotic basis of order $`h`$ that loses order-$`h`$ coverage after every infinite subset deletion has an infinite subset deletion leaving an asymptotic basis of order $`h+1`$. The catalogue allows at most $`h`$ summands. Formal Conjectures uses exactly $`h`$ summands with repetition. The following results apply in either convention, with repetitions permitted throughout. An order is a coverage bound in the specified convention. [Problem 881](https://www.erdosproblems.com/881) · [Catalogue definitions](https://www.erdosproblems.com/definitions) · [Pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/881.lean) · [Erdős, 1998](https://doi.org/10.1515/9783110809794.169)

For $`S\subseteq\mathbb N_0`$ write $`S(t,M)=|S\cap[t,t+M)|`$, with nonnegative integer starts $`t`$ and positive integer lengths $`M`$. Use the densities

```math
d^*(S)=\limsup_{M\to\infty}\sup_{t\ge0}\frac{S(t,M)}M,\qquad
d_*(S)=\liminf_{M\to\infty}\inf_{t\ge0}\frac{S(t,M)}M,\qquad
\underline d(S)=\liminf_{M\to\infty}\frac{S(0,M)}M.
```

Let $`r_3(L)`$ denote the largest size of a subset of $`\{0,\ldots,L-1\}`$ containing no nonconstant three-term arithmetic progression.

**Theorem.** Let $`h\ge1`$ and let $`A\subseteq\mathbb N_0`$ be an asymptotic basis of order $`h`$.

1. If $`\delta=d^*(A)>0`$, then for every $`0<\varepsilon<\delta^3/2`$ there is $`B\subseteq A`$ such that $`A\setminus B`$ is an asymptotic basis of order $`h+1`$ and $`d^*(B)>\delta^3/2-\varepsilon`$.
2. Let $`\rho`$ be either $`\underline d`$ or $`d_*`$ and suppose $`\delta=\rho(A)>0`$. For every integer $`L\ge3`$ with $`r_3(L)/L<\delta`$, there is $`B\subseteq A`$ such that $`A\setminus B`$ is an asymptotic basis of order $`h+1`$ and
   

```math
\rho(B)\ge\frac{\delta-r_3(L)/L}{\lfloor(L-1)/2\rfloor+1}.
```

The source's infinite-deletion minimality assumption is unnecessary for these claims. Both bounds are positive under their stated quantifiers, so each deletion is infinite. Roth's theorem gives $`r_3(L)/L\to0`$, supplying admissible lengths in part 2. The endpoint in part 1 is a lower bound on the supremum of deletion densities. The two parts make separate existence assertions. The deletion in part 1 may depend on $`\varepsilon`$, and the deletion in part 2 may depend on $`\rho`$ and $`L`$. [Roth](https://doi.org/10.1112/jlms/s1-28.1.104)

## A repair lemma

Let $`D,g\ge1`$ be integers. Suppose a proposed survivor set $`A\setminus B`$ contains

```math
c-Dg,c-(D-1)g,\ldots,c+Dg
```

for some $`c\ge Dg`$. Suppose also that for each $`x\in B`$ there is a $`j\in\{1,\ldots,D\}`$ such that both $`x-jg`$ and $`x+jg`$ survive. For all sufficiently large $`n`$, start with an order-$`h`$ representation of $`n-c`$ in $`A`$. At each occurrence of a deleted summand, choose one of its two surviving neighbors. Use the negative shift if the accumulated shift so far is positive and the positive shift otherwise. If a multiple of $`g`$ lies in $`[-Dg,Dg]`$, this step keeps it in that interval, since the chosen magnitude lies between $`g`$ and $`Dg`$. Thus the final shift $`s`$ is a multiple of $`g`$ with $`|s|\le Dg`$. Appending the surviving anchor $`c-s`$ gives $`n`$ with one additional summand. The argument also applies to a representation with fewer than $`h`$ summands.

## The upper Banach bound

For $`d\ge1`$, write

```math
C_d=\{x\ge d:x-d,x,x+d\in A\}.
```

View $`A`$ as a subset of $`\mathbb Z`$. Its upper Banach density is the same with integer or nonnegative starts, since each interval of length $`M`$ starting below zero contains no more points of $`A`$ than $`[0,M)`$. The same holds for its translated center sets below. Corollary 1.5 of Bergelson, Host and Kra makes the set of integer $`d`$ with

```math
d^*(A\cap(A+d)\cap(A+2d))>\delta^3-2\varepsilon
```

syndetic in $`\mathbb Z`$. In particular some such $`d`$ is positive. Here $`A+d=\{a+d:a\in A\}`$ and the triple intersection is $`C_d+d`$. Translation preserves upper Banach density, as one sees by taking the supremum over integer starts. [Bergelson–Host–Kra, Corollary 1.5](https://people.math.osu.edu/bergelson.1/BHK.pdf)

Partition $`C_d`$ according to $`\lfloor x/d\rfloor\bmod 2`$. Subadditivity of $`d^*`$, obtained from the interval count inequality and the limsup, gives one color of upper Banach density at least $`d^*(C_d)/2`$. Pick any $`c\in C_d`$ and let $`B`$ be the points of that color above $`c+d`$. A finite cutoff leaves the density unchanged. The three anchors $`c-d,c,c+d`$ survive. For $`x\in B`$, both neighbors $`x\pm d`$ are in $`A`$ and have the other color, so they survive as well. The repair lemma with $`D=1`$ and $`g=d`$ gives the order-$`h+1`$ basis. Its deletion has $`d^*(B)\ge d^*(C_d)/2>\delta^3/2-\varepsilon`$.

## The lower-density bound

Fix a length $`L`$ from part 2 and set $`D=\lfloor(L-1)/2\rfloor`$. Either lower-density hypothesis implies positive lower asymptotic density, since the infimum over starts is at most the count at start zero. Szemerédi's theorem supplies a progression $`a,a+g,\ldots,a+2Dg`$ in $`A`$ with $`g\ge1`$. Set $`c=a+Dg`$, $`K=a+2Dg`$, and $`U=\bigcup_{j=1}^{D} C_{jg}`$. [Szemerédi](https://doi.org/10.4064/aa-27-1-199-245)

Scan the candidates $`x\in U`$ above $`K`$ in increasing order, selecting $`x`$ into $`B`$ if no earlier selected candidate is at one of the distances $`g,2g,\ldots,Dg`$. The increasing recursion is well-defined on the nonnegative integers. Any two selected points avoid all these distances. Each selected point belongs to some $`C_{jg}`$, so both neighbors for that gap survive. All the anchors through $`K`$ survive too. Apply the repair lemma.

For the density estimate, let $`I=[t,t+M)`$. In each residue modulo $`g`$, split the points of $`I`$ into consecutive length-$`L`$ blocks of step $`g`$, leaving at most $`L-1`$ points per residue. In each full block the points of $`A\setminus U`$ contain no nonconstant three-term progression. Such a triple would have common gap $`jg`$ with $`1\le j\le D`$, so its center would be in $`U`$. The number of full blocks is at most $`M/L`$, hence

```math
|(A\setminus U)\cap I|\le M r_3(L)/L+g(L-1).
```

Every candidate above $`K`$ is either selected or blocked by a selected point at one of the $`D`$ smaller positions $`x-jg`$. Each selected point accounts for itself and at most $`D`$ later candidates. A candidate in $`I`$ assigned to a blocker to the left of $`I`$ lies in the first $`Dg`$ positions of $`I`$. At most $`K+1`$ points were excluded by the anchor cutoff. Combining these counts gives

```math
(D+1)B(t,M)\ge A(t,M)-M r_3(L)/L-g(L-1)-(K+1)-Dg.
```

All three error terms are fixed when $`A,L`$ and the anchor are fixed. Divide by $`M`$. For $`\underline d`$ use $`t=0`$ before taking the liminf. For $`d_*`$ take the infimum over $`t`$ before taking the liminf. Both yield the displayed bound.

## A fixed-gap obstruction for both lower densities

For $`j\ge1`$ put $`t_j=2^{2^j}`$ and $`d_j=1+v_2(j)`$, where $`v_2(j)`$ is the exponent of 2 in $`j`$. Include $`[0,t_1)`$ in $`A`$. For $`t_j\le x<t_{j+1}`$, include $`x`$ when its color modulo 3 is 0 or 1, using the integer-valued color function

```math
f_{d_j}(x)=
\begin{cases}
x,&3\nmid d_j,\\
x+\lfloor x/d_j\rfloor,&3\mid d_j.
\end{cases}
```

The difference $`f_d(x+d)-f_d(x)`$ is the fixed integer $`d`$ or $`d+1`$ according to the case, and is nonzero modulo 3. Thus three terms spaced by $`d`$ inside a block using $`f_d`$ hit all three colors.

On any subinterval of one block the count differs from two-thirds of its length by at most 4, uniformly in $`d_j`$. For $`3\nmid d_j`$, the rule is periodic modulo 3. For $`3\mid d_j`$, split at the multiples of $`d_j`$. Full pieces of length $`d_j`$ have exactly two-thirds occupancy, since the floor is constant and their length is divisible by 3. At most two partial pieces each have count error at most 2. The initial block has length 4, so it obeys the same error bound. Consecutive boundaries $`t_j,t_{j+1}`$ are separated by at least $`2^j`$. Hence an interval of length $`M`$ contains at most $`1+\lceil\log_2(M+1)\rceil`$ boundaries, since among the indices beyond $`\lceil\log_2(M+1)\rceil`$ it can contain at most one. The total counting error is $`O(\log(M+1))`$, uniformly in the start. The lower and upper Banach densities and the natural density of $`A`$ are all $`2/3`$.

Fix $`d\ge1`$. Infinitely many $`j`$ have $`d_j=d`$, namely $`j=2^{d-1}(2m+1)`$ for $`m\ge0`$. On those blocks $`C_d`$ misses the interior $`[t_j+d,t_{j+1}-d)`$ by the three-color calculation. Consequently $`d_*(C_d)=0`$ and

```math
\frac{|C_d\cap[0,t_{j+1})|}{t_{j+1}}
\le \frac{t_j+2d}{t_{j+1}}\longrightarrow0
```

along those indices. Every subset of a single $`C_d`$ has both lower densities zero. Yet for sufficiently large $`n`$, more than half the points of $`[0,n]`$ belong to $`A`$. The subsets $`A\cap[0,n]`$ and $`n-(A\cap[0,n])`$ then intersect, giving an exact two-term representation of $`n`$. Since $`0\in A`$, padding gives exact coverage at every order $`h\ge2`$. This example concerns the fixed-gap method on a dense basis.

## Prior work and scope

Nathanson and Sárközy proved in 1989 that an exact order-$`h`$ basis with lower asymptotic density strictly greater than $`1/h`$ admits a deletion of positive asymptotic density preserving order $`h`$. Lee independently proved the existence conclusion at exact order two for arbitrary bases and gives the at-most version by zero padding. Chen and Yang construct exact minimal asymptotic bases of every order $`h\ge3`$ at every natural density between 0 and $`1/h`$. These give instances in the density range of the present theorems. [Nathanson–Sárközy](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-67.pdf) · [Lee's proof at the November 2026 pin](https://github.com/BruceLoveLee000/erdos-lean-proofs/blob/80247e42e2e54148667da9bd5cfe6ff62e633569/ErdosProofs/Erdos881/PROOF.md) · [Chen–Yang, September 2026](https://arxiv.org/abs/2609.08706v1)

The v1.43.0 project proof uses a fixed gap and two protected anchors $`a,a+d`$. It pairs deleted summand occurrences to leave a net shift of $`0`$ or $`d`$, and uses finite Roth to obtain a deletion of qualitative positive upper Banach or upper asymptotic density under the corresponding hypothesis. [Pinned v1.43.0 proof](https://github.com/Toolbloxindex/solved-problems/blob/44e764047137eface02f0e4941a941b1000c1651/results/erdos881-balanced-deletion/PROOF.md)

The refinements here are the cubic upper Banach estimate and the uniform lower-density estimate using an anchor progression and several allowed gaps. Bergelson–Host–Kra supplies a progression count for the upper Banach estimate. Roth and Szemerédi supply the progression bounds and anchor existence used in the lower-density estimate. The deletion claims are the written arguments above. The unrestricted source question at higher orders in the zero upper Banach density regime remains outside their scope.
