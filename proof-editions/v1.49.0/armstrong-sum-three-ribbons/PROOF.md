# Equal-length ribbons in Armstrong’s sum-three slices

## Theorem

For every integer $a\ge5$ with $\gcd(a,6)=1$, the two singleton weight slices at $3$ and $(a-1)^2-3$ in Armstrong’s Conjecture 10.2 admit partitions into saturated chains of exactly $a$ vertices. More precisely, the two-layer extension of an inner-box partition works with the carried start swap and all prescribed ends, and produces a partition with the single fresh late start swap described below. The shell can use the explicit initial and final rank ranges at every width. The theorem concerns these two cuts for every eligible $a$. [Armstrong, Definition 10.1 and Conjecture 10.2](https://doi.org/10.1007/s00026-026-00819-9)

## Coordinates and the two-layer problem

Write $`P_w=\{(x,y,z):0\le x\le y\le z\le w\}`$, with the coordinatewise order and rank $x+y+z$. The sum-three weight slice records three occupied indices, counting repetitions, in $0,\ldots,a-2$. This identifies it with $`P_{a-2}`$. The tilted coordinates of the weight vector are its suffix sums, which count how many of the three indices exceed each threshold. The coordinatewise order on sorted triples is equivalent to the suffix-count order. Incrementing one index by one increases exactly one suffix count by one, so the resulting step is saturated in Armstrong’s order.

For the inner box $`P_w`$, the desired path length is $w+3$. Put $`[j]=1+q+\cdots+q^{j-1}`$ and $`S_a=[a-1][a-2]/([2][3])`$. The Gaussian rank polynomial of $`P_w`$ is $`[w+3]S_{w+3}`$. Thus the start counts of a length-$`(w+3)`$ partition must be the coefficients of $`S_{w+3}`$. The prescribed starts are the highest available $y$ on $x=0$ in each rank, in the required number. The prescribed ends are their images under $`\rho_w(x,y,z)=(w-z,w-y,w-x)`$.

The two-layer step takes $m=n-4$ to $n\equiv2\pmod 6$, $n\ge14$. At $n=14$ the old starts and ends are both prescribed. For $n\ge20$ all old ends are prescribed and the old starts are prescribed except for

```math
(0,m-2,m-2)\longmapsto(0,m-3,m-1).
```

Translate each path by $(2,2,2)$ and extend it backwards by two $`x`$-steps and forwards by two $`z`$-steps. These paths are disjoint because their translated core is covered exactly once and the extra points come from distinct starts and ends on opposite sides. They have $n+3$ vertices. The remaining task is to cover the exterior of the core with the attachment points removed. This shell is independent of how the old starts are paired with the old ends. The required target ends are prescribed and the required target starts differ from prescribed starts only by the fresh swap

```math
(0,n-1,n-1)\longmapsto(0,n-2,n).
```

## Shell rows and exchanges

Put $n=3k+2$, with $k$ even. Sort the shell into the outer and inner layers $d=\min(x,n-z)=0,1$. At fixed rank $r$ and layer $d$, the ordinate $y$ determines the point as

```math
(\max(d,r-y-(n-d)),\ y,\ \min(n-d,r-y-d)).
```

Before removing the attachment points, the ordinate interval is

```math
[\max(d,\lceil(r-n+d)/2\rceil),\ \min(n-d,\lfloor(r-d)/2\rfloor)].
```

A canonical low attachment from an old start at rank $s$ removes one of the highest ordinates at rank $r=s+4+d$. Indeed $s\le2m-2$ on the support of the old start polynomial, so the highest old ordinate is $\lfloor s/2\rfloor$, and it is translated by two. The high attachments remove the lowest ordinates by reflection, which uses the canonical start set because the old ends are prescribed. At the inherited swap, the low ordinate removed at rank $2n-8+d$ is $n-5$ instead of $n-4$. The rank is unique in either layer, and the old coefficient there is one by reciprocity at degree two.

The residual birth polynomial is

```math
S_{n+3}-q^4 S_{n-1}=(1+q^2)[2n-1]/[3].
```

Multiplying by $(1-q^2)(1-q^3)$ gives the numerator difference $(1-q^4)(1-q^{2n-1})$. Thus there is one shell birth at each rank in $`\{3i,3i+2:0\le i\le2k\}`$ and the corresponding death is $n+2$ ranks later. Without either swap the incoming old starts are a top segment of the target prescribed starts. They leave one new start at each shell birth. For the inherited swap, the target coefficient at $2n-8$ is two, by reciprocity from degree six. The two solutions of $2u+3v=6$ give the two highest choices on the face. Thus either old attachment ordinate is prescribed there, and the highest shell start is the restored point. The final fresh swap chooses the next ordinate down on the outer row, where $(0,n-2,n)$ is available. Required shell deaths are the reflections of the canonical shell births.

Here is the row arithmetic used in the construction. Let $p(s)$ count solutions to $2u+3v=s$ in nonnegative integers, with $p(s)=0$ for $`s<0`$. For $s\ge0$, $p(s)=\lfloor(s+2)/2\rfloor-\lfloor(s+2)/3\rfloor$, by the six residues. With $v=r-d$, the canonical top cutoff subtracts

```math
p(v-4)-p(v-n-2)-p(v-n-1)+p(v-2n+1)
```

from the upper end of the original layer interval. This follows from the two numerator factors of $`S_{n-1}`$. The bottom cutoff is its reflection about rank $3n$ and ordinate $n/2$. In particular, for $n\le v\le2n-2$, the remaining upper end is

```math
1+\lfloor(v-2)/3\rfloor+\lfloor(v-n+2)/3\rfloor,
```

by $p(x-2)+p(x-1)=\lfloor(x+2)/3\rfloor$ for $x\ge0$. At a canonical birth $r=n+3j+i$ with $i=0,1$, this outer upper end is $`k+1+2j+i>r-n`$. It is on $x=0$ and cannot be deleted by a high attachment at $z=n$. Earlier births are below rank $n$. Canonical deaths are therefore at the lowest outer ordinates. The changed outer attachment is at rank $2n-8$, where there is no death.

When a path stays in a layer, it can keep $y$ or increase it by one. Either move is a literal unit step if the two ordinates belong to the appropriate rows, by the displayed inverse. An outward crossing is a $`z`$-step at fixed $y\le r-n$, and an inward crossing is an $`x`$-step at fixed $`y>r-n`$. Once crossing edges, births and deaths have been reserved, the increasing bijection between the remaining ordinates in each layer is the only possible same-layer matching. In the regular transitions below it exists with the following explicit description. If both outer intervals after deleting endpoints are $`[L,U]`$, and the inner intervals are $`[L,U-1]`$ and $`[L+1,U]`$, then no crossing fixes outer ordinates and increments all inner ordinates. With outward ordinate $u$ and inward ordinate $v$, any $`L\le u\le r-n<v\le U`$ works. The outer ordinates increase by one precisely on $`[u,v)`$ after removing the crossing source. The inner ordinates increase by one precisely below $u$ or at least $v$ after removing the crossing source. This describes the increasing matching on the remaining positions. In list indices $p=u-L$, $q=v-L$, remove item $p$ from the inner list and insert it as item $p$ in the outer list after removing the inward item $q$. Insert the inward item at index $q-1$ in the inner list after the outward deletion. Indices in these lists start at zero.

The rank $b=n+3j$ starts a regular block with $1\le j\le k-3$. Its rows before the inherited change at the last endpoint are

| Rank | Outer ordinates | Inner ordinates |
|---|---|---|
| $b$ | $`[2j,k+1+2j]`$ | $`[2j,k+2j]`$ |
| $b+1$ | $`[2j,k+2+2j]`$ | $`[2j+1,k+1+2j]`$ |
| $b+2$ | $`[2j+1,k+2+2j]`$ | $`[2j+2,k+2+2j]`$ |
| $b+3$ | $`[2j+2,k+3+2j]`$ | $`[2j+2,k+2+2j]`$ |

These are obtained by substituting the four ranks in the cutoff formula. The $b+3$ outer maximum is replaced by the next larger ordinate when $n\ge20$ and $b+3=2n-8$, and that point is the new birth. The prescribed birth at $b+1$ is the outer maximum. The deaths at $b+1,b+2$ are the outer minima. After deleting the endpoint vertices, the first two transitions of the block have the exchange rule above with $r-n-L=j$ in both cases. The third transition preserves both lists after deleting the death and appending the next birth. Its continuing ordinates are unchanged, including at the first defect.

## Labels and initial moves for $k\ge10$

Use the birth ranks as labels. Write

```math
A_i=3i\ (0\le i\le k),\quad B_i=3i+2\ (0\le i<k),\quad
 C_i=n+3i\ (0\le i\le k),\quad D_i=n+3i+1\ (0\le i<k).
```

For $r\le n-1$ the two ordinate intervals are $`[0,\lfloor(r+1)/3\rfloor]`$ and $`[1,\lfloor r/3\rfloor]`$, from the same cutoff with the reflected cutoff zero. Give label $`A_i`$ outer ordinate $i$. Give label $`B_i`$ ordinate $i+1$, outer at birth and inner thereafter. These moves fill every row and each step is either the single inward $`x`$-step at birth or a $`z`$-step at constant ordinate. At rank $n-1$ the lists are $`A_0,\ldots,A_k`$ and $`B_0,\ldots,B_{k-1}`$. The canonical shell reflects in the two faces. The inherited and fresh changes are outside the suffix. Reflect the initial construction, reverse each path, and map labels by $b\mapsto2n-2-b$ to obtain the suffix from rank $2n+1$ onwards. Its lists at $2n+1$ are $`C_0,\ldots,C_k`$ and $`D_0,\ldots,D_{k-1}`$.

On the step into rank $n$ keep the old ordinates and append $`C_0`$ in the outer list. From $n$ to $n+1$ send $`A_2`$ inward at ordinate 2 and append $`D_0`$ outside. The outer rows before endpoint removal are $`[0,k+1]`$ and $`[1,k+2]`$, and the inner rows are $`[1,k]`$ and $`[1,k+1]`$. The same-layer increasing matching moves the first two outer ordinates up by one, and moves up by one every old inner ordinate at least 2. The inner list becomes $`B_0,A_2,B_1,\ldots,B_{k-1}`$. From $n+1$ to $n+2$ increase every inner ordinate by one and keep the outer ordinates fixed. End $`A_0`$ at the outer minimum at $n+2$, then append $`C_1`$ at $n+3$ with no crossing. The inner interval is unchanged on this last step. These initial rows follow from the cutoff formula, giving outer rows $`[1,k+2]`$ at $n+1,n+2$ and inner rows $`[1,k+1]`$, $`[2,k+2]`$, $`[2,k+2]`$ at $n+1,n+2,n+3$.

Use the following first two regular blocks. Unlisted steps have no crossing.

| Block | Phase | Out | In |
|---|---|---|---|
| $j=1$ | $0$ | $`B_0`$ | $`D_0`$ |
| $j=1$ | $1$ | $`B_1`$ | $`D_1`$ |
| $j=2$ | $1$ | $`A_2`$ | $`D_2`$ |

For the three pairs the outgoing indices $p$ are $0,1,0$ after the required death deletion. The incoming indices $q$ are $k,k+1,k+1$, respectively. The outgoing slots insert the labels in increasing order outside. In block 1, $`B_0`$ ends after phase 0 and $`A_1`$ after phase 1. In block 2, $`B_1`$ is already outside to end after phase 0, and $`A_2`$ ends immediately after its outward move. In the inner list, $`D_0`$ was inserted just before $`B_{k-1}`$, and $`D_1,D_2`$ were appended. At the start of block 3 the outer list is increasing and the inner list is

```math
B_2,\ldots,B_{k-2},D_0,B_{k-1},D_1,D_2.
```

## Regular blocks from $j=3$ through $j=k-4$

In phase 0 of every such block send $`B_{j-1}`$ out. Send $`C_j`$ in for odd $j$, and $`D_{j-1}`$ in for even $j$. In phase 1 put $s=2j-k-1$. If $s\ge3$, send $`C_s`$ out and $`D_{s+1}`$ in. Otherwise use no crossing. There is no crossing in phase 2.

We verify these choices inductively. At the beginning of block $j$, the early labels in the inner list are $`B_{j-1},\ldots,B_{k-2},B_{k-1}`$, with $`D_0`$ just before $`B_{k-1}`$. All other late labels in the list follow $`B_{k-1}`$. The outer list is increasing. Phase 0 therefore puts $`B_{j-1}`$ at the outer minimum, its end. For odd $j$ the entering $`C_j`$ occupies the outer maximum and is appended at inner top. For even $j$ the entering $`D_{j-1}`$ is the second-highest outer label, since it was born in the preceding block and has not been inserted. The only newer outer label is $`C_j`$. A phase-1 exchange in the preceding block would have taken $D$ with subscript $`2(j-1)-k<j-1`$, so it leaves $`D_{j-1}`$ available. It is inserted just below the inner top $`C_{j-1}`$, which entered in the preceding block. That temporary label has not yet reached its removal cycle. In particular, the $D$ labels remain increasing within the inner list and each temporary $`C_s`$ lies just after $`D_s`$ once $`D_s`$ enters, until the temporary label leaves. The new birth $`D_j`$ appends outside. Both phase-0 pairs have outgoing index 0 and a permitted incoming index.

For a phase-1 removal with $s\ge3$, the temporarily inserted labels with smaller indices are already out, since $s$ increases by two per cycle. The next temporary label $`C_{s+2}`$ is already in, since $s+2\le j$. Its preceding label $`D_{s+1}`$ is the one skipped when $`C_{s+2}`$ entered. All $`D_0,\ldots,D_s`$ are inside. The first three entered at the start, later odd-indexed $D$ labels enter in the next even block, and each earlier skipped even-indexed $`D_t`$ enters in the removal of $`C_{t-1}`$. For this count, phase 0 has already removed $`B_{j-1}`$ from the inner list, and its endpoint is removed from the source outer row. There are $k-j$ remaining early labels in the inner layer and $k-j+1$ early outer labels. Thus the index of $`C_s`$ in the inner list is $k-j+s+1=j$. Among the $2s+3$ late labels less than $`D_{s+1}`$ there are $s+2$ in the inner layer, namely $`D_0,\ldots,D_s`$ and $`C_s`$. Its outer index is therefore $k-j+1+(2s+3)-(s+2)=j+1$. The crossing is legal at the cutoff. The outgoing $`C_s`$ is inserted in increasing order since $2s$ late labels are smaller, of which $s$ are inside before the crossing. The entering $`D_{s+1}`$ takes exactly the vacated inner index $j$, just after $`D_s`$ and before the larger $D$ labels. It is also before any later temporary $C$ label. This proves the claimed ordering. The $`A_j`$ endpoint is at the first outer slot after phase 1, unchanged by this exchange at $j\ge1$. Phase 2 removes that end and appends the next $C$ birth. The result has the same list description at the next block.

Equivalently, at the beginning of block $j$ in this range or at $j=k-3$, a temporary $`C_s`$ is inside exactly when $s$ is odd, $`3\le s<j`$, and $j\le(k+s+1)/2$. Among the born $`D_t`$ labels, $`D_0,D_1,D_2`$ are inside, odd $`D_t`$ with $t\ge3$ are inside when $`t+1<j`$, and even $`D_t`$ with $t\ge4$ are inside when $`k+t<2j`$. The list rule proved above orders these surviving labels, so these membership conditions determine the whole block entrance.

## Terminal moves for $k\ge10$

The remaining transitions have source rank $r=2n+h$ with $-11\le h\le0$. Use the following pairs. A blank row has no crossing. End a label at its prescribed end, and add each birth at its prescribed vertex, throughout this table.

| $h$ | Out | In |
|---:|---|---|
| $-11$ | $`B_{k-4}`$ | $`D_{k-4}`$ |
| $-10$ | $`C_{k-7}`$ | $`D_{k-6}`$ |
| $-9$ | | |
| $-8$ | $`B_{k-3}`$ | $`C_{k-2}`$ |
| $-7$ | $`B_{k-1}`$ | $`D_{k-3}`$ |
| $-6$ | | |
| $-5$ | $`B_{k-2}`$ | $`D_{k-2}`$ |
| $-4$ | | |
| $-3$ | | |
| $-2$ | $`C_{k-5}`$ | $`D_{k-1}`$ |
| $-1$ | $`C_{k-2}`$ | |
| $0$ | | |

At the start of the table the temporary labels still inside are $`C_{k-7}`$ and $`C_{k-5}`$. The $D$ labels born so far are inside except $`D_{k-6}`$ and $`D_{k-4}`$. The inner order is

```math
B_{k-4},B_{k-3},B_{k-2},D_0,B_{k-1},D_1,\ldots,D_{k-7},C_{k-7},D_{k-5},C_{k-5}.
```

Here $k=10$ also fits the formula because $`D_2`$ entered at the start. Use the ordinary phase-0 exchange at $-11$, putting $`D_{k-4}`$ just below $`C_{k-5}`$. The ordinary phase-1 removal rule with $s=k-7$ still works at $-10$ because the choice at $-11$ changes only labels above the paired insertion indices. This sends out $`C_{k-7}`$ and inserts $`D_{k-6}`$ between $`D_{k-7}`$ and $`D_{k-5}`$. The usual early endpoints $`B_{k-4}`$ and $`A_{k-3}`$ end at ranks $2n-10,2n-9$. After the step at $-9$ the inner list starts with $`B_{k-3},B_{k-2},D_0,B_{k-1}`$ and then has $`D_1,\ldots,D_{k-4},C_{k-5}`$. The outer list is increasing.

For clarity the last rows from $-8$ onward, calculated using the same top and bottom cutoffs, are as follows.

| $h$ | Outer ordinates | Inner ordinates |
|---:|---|---|
| $-8$ | $`[2k-4,n-6]\cup\{n-4\}`$ | $`[2k-4,n-6]`$ |
| $-7$ | $`[2k-4,n-4]`$ | $`[2k-3,n-6]\cup\{n-4\}`$ |
| $-6$ | $`[2k-3,n-4]`$ | $`[2k-2,n-4]`$ |
| $-5$ | $`[2k-2,n-3]`$ | $`[2k-2,n-4]`$ |
| $-4$ | $`[2k-2,n-2]`$ | $`[2k-1,n-3]`$ |
| $-3$ | $`[2k-1,n-2]`$ | $`[2k,n-2]`$ |
| $-2$ | $`[2k,n-1]`$ | $`[2k,n-2]`$ |
| $-1$ | $`[2k,n-1]`$ | $`[2k+1,n-1]`$ |
| $0$ | $`[2k+1,n]`$ | $`[2k+2,n-1]`$ |
| $1$ | $`[2k+2,n]`$ | $`[2k+2,n-1]`$ |

At $-8$ the outward move uses $y=2k-4$ at the inner bottom and the inward move uses $y=n-4$ at the restored outer top. After reserving these and the new birth $`D_{k-2}`$, all continuing outer ordinates rise by one and all continuing inner ordinates stay fixed. The two crossings go across the cutoff at $n-8$. At $-7$, delete the end of $`B_{k-3}`$. The ordered outer shift from the previous step has carried $`D_{k-3}`$ to the second-highest ordinate. The outgoing $`B_{k-1}`$ is at $u=2k-1$ and the incoming $`D_{k-3}`$ is at $v=n-5$. Here $`u\le n-7<v`$. The outer matching is the usual ordered insertion and places $`B_{k-1}`$ just before $`A_k`$. Inside, all ordinates below $u$ rise by one, the remaining ones stay fixed, and $`D_{k-3}`$ fills the missing $n-5$. The new outer minimum at $-6$ is $`A_{k-2}`$, its end. Drop it and append $`C_{k-1}`$, keeping the other ordinates on this step.

At $-5$ use the ordinary exchange with the inner minimum $`B_{k-2}`$ and outer second-highest $`D_{k-2}`$. This places $`D_{k-2}`$ below $`C_{k-2}`$ and after the earlier $D$ labels. The latter temporary label remains inner top. The no-crossing step at $-4$ removes the end of $`B_{k-2}`$ and raises all inner ordinates by one. At $-3$ remove $`A_{k-1}`$ and add the fresh swapped birth $`C_k`$ at $y=n-2$. Every continuing ordinate is fixed except that of $`D_{k-1}`$, which advances from $n-2$ to $n-1$ in the outer layer. The inner list at $-2$ is $`D_0,\ldots,D_{k-4},C_{k-5},D_{k-3},D_{k-2},C_{k-2}`$.

At $-2$ the inward $`D_{k-1}`$ is at $v=n-1$ and the outward $`C_{k-5}`$ is at $u=n-5$. The exchange keeps the outer minimum $`B_{k-1}`$ at its prescribed end. There are two live early outer labels and $k-5$ lower $C$ labels before the outgoing one, so the insertion restores increasing outer order. The inner list remains increasing among the $D$ labels. The remaining temporary $`C_{k-2}`$ now has inner ordinate $n-2$. At $-1$ it goes outward at that ordinate while $`B_{k-1}`$ ends at the outer minimum. In the inner row the lower continuing ordinates rise by one, and the higher ones stay fixed. Outside, its insertion shifts only the two highest continuing ordinates up by one. There are $k-2$ earlier $C$ labels and one remaining early $A$ label, so the insertion is in increasing order. At $0$ delete that remaining $`A_k`$ at its prescribed end. The remaining ordinate lists are unchanged on this step. They are exactly the required suffix lists, so the explicit reflected suffix completes every path.

Each rank is covered once, and each continuing label traverses a unit step. The labels are introduced at the prescribed starts with the stated swap and removed at the prescribed deaths, each exactly $n+2$ steps after birth. This proves the extension for every $n=3k+2$ with even $k\ge10$.

## Bases and passage to Armstrong’s two cuts

The three remaining two-layer widths $n=14,20,26$ are supplied by the explicit shell paths in `bases.json`. The same file gives inner partitions at $a=5,7,11,13$, with both endpoint sets prescribed at $a=13$. The exact checker enumerates the sorted triples and checks every listed step, vertex multiplicity, length and required endpoint in these finite cases. The general-width schedule above is a mathematical argument independent of the sample computations. [Base paths](https://github.com/Toolbloxindex/solved-problems/blob/v1.49.0/results/armstrong-sum-three-ribbons/bases.json) · [Exact checker](https://github.com/Toolbloxindex/solved-problems/blob/v1.49.0/results/armstrong-sum-three-ribbons/verify.py)

For the needed one-layer step, let its target inner width be $N=6t+4$ and its source width $N-2$. The published prescribed-to-prescribed construction translates by $(1,1,1)$ and attaches one $`x`$-step before and one $`z`$-step after each old path. In that construction the shell path with label $j=4t+1$, born at rank $3j=2N-5$, begins

```math
(0,N-3,N-2),\quad(0,N-3,N-1),\quad(0,N-2,N-1).
```

This follows directly from its displayed ordinate formula. The late swap at the source changes the occupied lower attachment from $(0,N-2,N-2)$ to $(0,N-3,N-1)$. Replace the middle vertex of the displayed shell segment by $(0,N-2,N-2)$. The two unit moves change from $z,y$ to $y,z$, the shell ports now match the stretched cover, and the shell endpoints are unchanged. The sole start difference in the new cover is therefore $(0,N-2,N-2)\mapsto(0,N-3,N-1)$, with every end prescribed. This is exactly the carried hypothesis for the next two-layer step. [Published one-layer construction](https://github.com/Toolbloxindex/solved-problems/tree/bf8c8966c9ea45d96dc846472e3b31fdf81b1c83/results/armstrong-one-layer-ribbons)

Starting at $a=13$, the two-layer extension goes from $a\equiv1\pmod6$ to $a+4$ and the patched one-layer extension goes from $a\equiv5\pmod6$ to $a+2$. The starts and ends match at each step as proved above. This yields an inner partition for every $a\ge13$ with $\gcd(a,6)=1$, and the other three eligible sizes have their direct certificates. The largest-column face $z=a-2$ of the source triple box is partitioned by the uniform odd sum-two construction, since it is the two-index box of width $a-2$. Together with the inner partition this proves the sum-three cut. Finally, put $M=(a-1)^2$. Weight-coordinate complement by $a-1$ reverses the tilted order and sends the slice at 3 to the slice at $M-3$. These are singleton slices of Conjecture 10.2 because $2,3$ and $M-4,M-3$ are consecutive coprime cuts when $\gcd(a,6)=1$. Complement and reverse the chains to obtain the reflected partition. [Published odd sum-two construction](https://github.com/Toolbloxindex/solved-problems/tree/v1.13.0/results/armstrong-odd-two-ribbons)
