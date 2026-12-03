# The greedy queens difference counts ones in a Tribonacci prefix

## Source and exact scope

N. J. A. Sloane proposed the identity for the shifted differences of the two greedy queens sequences in 2016, and the OEIS entry records the subsequent proof. The checked result uses the following precise greedy rule and zero-based word indexing. [OEIS A276797 (2016)](https://oeis.org/A276797/internal) · [Queens in Exile (2020)](https://arxiv.org/abs/1907.09120).

Let $Y(0)=0$, $X(1)=1$, and $Y(1)=2$. At step $n\ge2$ an integer is used if it equals $Y(0)$ or an earlier $X(k)$ or $Y(k)$, $1\le k<n$. Choose $X(n)$ to be the least unused positive integer. Choose $Y(n)$ to be the least unused integer greater than $X(n)$ whose difference from $X(n)$ is neither an earlier difference $Y(k)-X(k)$ nor an earlier sum $Y(k)+X(k)$. Let $w$ be the infinite word obtained by iterating the substitution $0\mapsto01$, $1\mapsto02$, $2\mapsto0$ from $0$. Write $C_b(i)$ for the number of occurrences of letter $b$ in the first $i$ positions of $w$.

**Theorem.** For any pair $X,Y:\mathbb N\to\mathbb N$ obeying these rules and every $n\ge1$,
$$
(Y(n)-X(n))-n=C_1(n-1),
$$
with subtraction on natural numbers.

## Proof

### Block boundaries

Each finite substituted word is a prefix of the next because the first iteration starts with $0$ and substitution preserves prefixes. After $j$ iterations the word has at least $j+1$ letters, since substituting its initial $0$ adds one letter and no other letter shortens. In particular the $j$-th iteration already contains position $j$, as in the checked definition. It follows that $w$ is a fixed point of the substitution. If $B(i)$ is the start of the block produced by letter $i$, then
$$
B(i)=i+C_0(i)+C_1(i),\quad C_0(B(i))=i,\quad C_1(B(i))=C_0(i).
$$
The first identity counts lengths of the first $i$ blocks. The latter two count the single initial zero in each block and the single one in each block of type $0\mapsto01$. Each zero occurs at a block start $B(i)$. Each one occurs at the second position of a block whose input is zero, so the positions of ones are exactly the $B(B(i))+1$. For the three input letters $0,1,2$, Lean checks that the output starts with $0$ and has length $2,2,1$, respectively, by evaluating the three blocks $01$, $02$ and $0$.

### Two partitions of the positive integers

Define
$$
x(i)=1+i+C_0(i),\qquad d(i)=1+i+C_1(i),\qquad
y(i)=x(i)+d(i),\qquad s(i)=x(i)+y(i).
$$
The sequences $x,d$ start at one and increase by either one or two. The gaps in $x$ are exactly $x(j)+1$ where $w_j=0$, and the gaps in $d$ are exactly $d(j)+1$ where $w_j=1$. Indeed the corresponding prefix count increases by one exactly for the stated letter, and a strictly increasing sequence with increments at most two misses only those gaps.

Since $y(i)=2+i+B(i)$, the zero count at $B(i)$ gives $y(i)=x(B(i))+1$. For the other gap identity, put $j=B(B(i))+1$. Then
$$
B(B(i))=B(i)+i+C_0(i),\qquad C_1(j)=i.
$$
The second equality uses $C_1(B(B(i)))=C_0(B(i))=i$ and $w_{B(B(i))}=0$. Therefore
$$
d(j)+1=3+B(i)+2i+C_0(i)=s(i).
$$
By the descriptions of the zero and one positions, $x,y$ partition the positive integers and $d,s$ do as well. The ranges within each pair are disjoint, and the sequences increase strictly. Also $x(i)<y(i)$ and $d(i)<s(i)$.

### The greedy choices

We prove by induction on $i$ that $X(i+1)=x(i)$ and $Y(i+1)=y(i)$. For $i=0$ these are $1,2$. Suppose the identities hold for all earlier indices. Then $x(i)$ is unused, by strict increase and disjointness of the two ranges. A positive integer smaller than $x(i)$ is either $x(j)$ with $j<i$, or $y(j)$ with $x(j)<y(j)<x(i)$, which again implies $j<i$. It is used in either case. Hence $X(i+1)=x(i)$.

The value $y(i)$ is likewise unused. Its difference $d(i)$ is allowed by strict increase of $d$ and disjointness from $s$. If $x(i)<m<y(i)$, the positive difference $m-x(i)$ is less than $d(i)$. By the second partition it is either $d(j)$ for $j<i$ or $s(j)$ with $d(j)<s(j)<d(i)$, again with $j<i$. Either way it is forbidden. Hence $Y(i+1)=y(i)$. Subtracting $X(i+1)$ and then $i+1$ from $y(i)$ leaves $C_1(i)$, proving the formula.

## Lean statements

`OMA.S_oeis_a276797.IsGreedyPair` defines the recurrence, and `OMA.S_oeis_a276797.main` states the prefix-count identity. `A276797.boundary_counts` counts letters at the substitution boundaries, `A276797.xy_cover` and `A276797.ds_cover` establish coverage, and `A276797.identify` proves the greedy identifications used by `OMA.solution`. [Audited statement](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a276797/statement.lean) · [Checked proof](https://github.com/Toolbloxindex/solved-problems/blob/v0.0.202612030011/results/oeis-a276797/proof.lean).
