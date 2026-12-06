The finite boundary table and Vandermonde's identity prove the exact excess. For the radius-five maximum, Fang's alternating-interval transfer reduces the loss-106 class to ordered pairs with no jointly alternating interval longer than 32. The shortest-path enumeration and fixed-budget decision search agree on all 896 representatives. Separate bounds handle pairs below the radius-three maximum and pairs with a strict radius-four deficit. The PDF gives the full proof, finite inputs and output.

### Exact finite reduction

### Transfer and lower bound

A jointly alternating interval is a maximal interval of paired columns on which both words alternate. Fang's Lemma 5 applies at radius cap $T=5$. If such an interval has length at least $2(2T+3)+T+1=32$, increasing its length by one, keeping the initial column and the componentwise XOR labels of the interval boundaries fixed, multiplies $F(z)=\sum_{s=0}^{5}I_sz^s$ by $\lambda=(1+\sqrt{1+4z})/2$ modulo $z^6$. One can therefore shorten every interval longer than 32 to 32 using the inverse operation. If the reduced pair has length $m$ and the original length is $m+h$, their profiles differ by the multiplier $\lambda^h$. Since $\lambda(0)=1$, admissibility is preserved in both directions. [Fang, Lemma 5 and Lemma 6](https://hexagonmath.org/pdf/2612.00024v1#page=6)

Let $Q_m(z)=20z^3+(20m-166)z^4+W(m)z^5$. Since $\lambda=1+z-z^2\bmod z^3$, we have $Q_m\lambda^h=Q_{m+h}\bmod z^6$. Thus for an admissible pair with $I_3=20$ the difference $I_5-W$ changes under extension by exactly $h(I_4-(20m-166))$, with the latter $I_4$ evaluated at the reduced pair.

The earlier explicit family uses $y_n=10011A_{n-5}$ and $x_n=A_{n-4}b_n$, where $A_j$ is alternating from zero and $b_n$ is $0110$ at odd $n$ and $1001$ at even $n$. The finite check below gives profile $Q_n$ at lengths 14 through 40, and $Q_{13}-z^5$ at 13. From length 40, increasing $n$ by one extends the jointly alternating interval from column 5 through column $n-4$. The new suffix of both words after this interval is the complement of the old one, so the boundary XOR labels are fixed. The transfer proves the same profiles at all larger lengths. The family and its intersection counts were first reported by Correia on 6 December 2026. [Correia, theorem and length-eight cutoff](https://doi.org/10.5281/zenodo.24899427)

### Saturated suffixes and the radius-four loss

For suffixes of lengths $r+a$ and $r+b$ with longest common subsequence length at most $r$, write $H_{a,b}=\binom{a+b}{a}$. The number of common words of length $r$ is at most $H_{a,b}$ by Sun–Ge Lemma 2.3. Call the suffixes saturated when this bound is attained. Matching a specified first bit at its earliest occurrence on each side preserves all possible tails following that bit. The two choices of first bit give disjoint sets of read words. [Sun–Ge, Lemma 2.3](https://arxiv.org/html/2606.25822v1#S2)

If both budgets are positive and the heads disagree, words of length $r$ choosing the first head or the second head have capacities $H_{a,b-1}$ and $H_{a-1,b}$. Their sum is $H_{a,b}$, so saturation forces both capacities to be attained. The first occurrence of the chosen head in the opposite suffix must be its second symbol. Skipping two or more symbols gives a strictly smaller binomial bound because the other budget is positive, and skipping more than the available budget makes the branch empty. The two greedy children, after removing each matched initial bit from the read, are saturated at length $r-1$. If the heads agree, then every length-$r$ word begins with their common bit. Otherwise prepending that bit would contradict the upper bound $r$ on longest length. Thus the child formed by removing both heads is saturated with the same budgets. If one budget is zero, the shorter word itself embeds in the other, and greedily matching its first bit leaves a saturated child whenever $r\ge2$.

These facts also show that every common subsequence in a saturated pair is contained in a longest one. Indeed, argue by induction on $r$ for maximal common subsequences under the subsequence order. If a budget is zero, the shorter word contains all common subsequences. When both budgets are positive and $r\ge1$, the empty word is extendible. A maximal nonempty word at equal heads must begin with the shared head, since otherwise prepending that head would extend it. At differing heads its first bit chooses one of the two saturated children. In either case its tail is maximal in the selected child, so induction gives length $r-1$ for that tail. At $r=0$ the empty word is the only common word.

The loss of a saturated suffix pair is $rH_{a,b}-J$, where $J$ counts common words of length $r-1$. The following recurrences are those of Fang's Appendix A.1, with the terminal implemented by counting common letters. [Fang, Appendix A.1](https://hexagonmath.org/pdf/2612.00024v1#page=9)

- At $r=1$, the suffixes must have exactly $H_{a,b}$ distinct common letters. The loss is $H_{a,b}-1$ because $J=1$ counts the empty word.
- For $r\ge2$ and a zero budget, $J$ is the number of runs of the shorter word. Deleting any one position from the same run gives the same word. Single deletions at two different positions give identical outputs exactly when the positions lie in the same run. The charge before advancing to the saturated child is 1 if the first two bits of the shorter word agree and 0 otherwise.
- For positive budgets and differing heads, $J$ is the sum of the two child counts. The loss is the sum of their losses plus $H_{a,b}$.
- For positive budgets and equal head $c$, the child formed by removing the heads contributes its own $J$. The additional words of length $r-1$ start with $1-c$ and are exactly the child's length-$(r-1)$ words with that initial bit. Their number is $h=H_{a,b}$ if both child heads are $1-c$, $h=0$ if both are $c$, and $h=H_{a-1,b}$ or $H_{a,b-1}$ if respectively the first or the second child's head is $c$. The charge added to the child's loss is $H_{a,b}-h$.

Every charge is nonnegative. At the root $a=b=3$ and $r=n-3$, so the total loss of an admissible pair with $I_3=20$ is $20(n-3)-I_4$. By Wang et al. Theorem 6 it is at least 106 for $n\ge13$ and is 106 exactly when the pair attains the radius-four maximum. [Wang et al., §II, Theorem 6](https://arxiv.org/html/2601.06503v2#S2.Thmtheorem6)

### Finite graph for the exact loss-106 class

Use zero-based indices and write $p=n-r$ at the step for a saturated suffix of remaining target length $r$. Its heads are at $p-a,p-b$. After processing at $p$, the new heads are at $(p+1)-a',(p+1)-b'$ for the child budgets. A multiplicity vector $v$ records the number of visits to each budget pair at that virtual position. Multiplying each local charge by its multiplicity and iterating the recursion computes the total loss. Budget indices stay between zero and three. The weighted sum $\sum_{a,b}v_{a,b}H_{a,b}=20$ is invariant, because the differing-head contributions satisfy Pascal's identity, and every zero-budget step preserves weight one.

Independently track a set $S$ of budget pairs for the existence of a common length-$(n-2)$ read. Start with $(2,2)$ at $p=2$. At each step with remaining length at least one, at differing heads try both first bits greedily within the two budgets. At equal heads matching both suffices because the first bit of any nonempty common word can be replaced by the shared head while preserving the tail. The terminal must leave $S$ empty after processing $p=n-1$. All branches used by the saturation calculation match an actual prefix, so this terminal condition also rules out any saturated test suffix having a common word longer than its target. The terminal common-letter count and the saturation transitions then imply $I_3=20$ by induction from the leaves.

A graph vertex consists of the most recent four paired columns, $v$ and $S$ just before processing $p=m-1$ for a prefix of length $m$, and $\min(m,13)$. Start at all $4^4$ four-column prefixes with $v_{3,3}=1$, all other multiplicities zero, and $S$ advanced through $p=2$. For each of the four appended columns, advance $S$ at $p=m-1$ using the previous four columns and advance $v$ at the same $p$ with the new column as lookahead. Add the weighted loss charge. Reject failed greedy matches and required saturation tests. At the terminal use the common-letter test and the final radius-two step. The four old columns and one lookahead suffice because the earliest head is at $p-3$. The terminal is allowed only at $m\ge13$. This is a finite graph by the bound on $v$, the finite choices for $S$ and the fixed column window. The loss recursion and radius-two existence test are due to Fang's Appendix A. The loss graph and the enumeration of reduced representatives are the additional steps used here to determine radius five. [Fang, Appendix A.2](https://hexagonmath.org/pdf/2612.00024v1#page=10)

For the first computation, determine the minimum prefix charge at each reachable vertex by shortest paths with nonnegative edge charges, stopping at charge 106. Every vertex on a history that finishes with loss 106 is reached at its minimum prefix charge. If a cheaper prefix reached the same vertex, it could take the identical continuation, finish at length at least 13, and contradict the published radius-four upper bound. This substitution may change the total length, which is why the capped length is part of the vertex. Keep only the edges that preserve the shortest-path relation and reach a terminal of total charge 106. Reconstruct the binary pairs along those edges, discarding a branch as soon as its current jointly alternating interval exceeds 32. The numerical checker also rejects a repeated vertex with the same trailing alternating length on the active path. The reconstructed pairs are exactly the ordered loss-106 pairs whose intervals all have length at most 32.

### Finite computation and the bound in the loss-106 class

The first computation above uses paired greedy endpoints to count $I_5$ for each representative. Each fixed output prefix has one pair of earliest endpoints, so adding multiplicities after transitions counts words rather than embeddings. A second computation uses a memoized decision search with the exact remaining loss budget and the alternating length in its state. It generates every accepted pair directly. It counts words by inclusion–exclusion on shorter input prefixes. When the input final bits agree, the new words that require both final bits are counted from one-shorter common reads, excluding those that permit an earlier occurrence of the bit on either side. Both computations use exact integers.

The graph computation has 12,064 reachable vertices within charge 106 and retains 338 vertices and 438 arcs after the terminal and minimum-distance tests. Both computations return 896 ordered pairs of lengths 13 through 40 with the following $I_5-W(m)$ frequencies.

| Difference | $-8$ | $-7$ | $-2$ | $-1$ | $0$ |
|---|---:|---:|---:|---:|---:|
| Count | 336 | 224 | 224 | 4 | 108 |

Four ordered pairs at length 13 attain 155, and the explicit witness attains the upper bound at every length from 13 through 40. An arbitrary admissible pair with $I_3=20$, $I_4=20n-166$ shortens to one of the enumerated pairs. If a shortening occurs the reduced length is at least 32. Otherwise its length is unchanged. The profile transfer preserves $I_3=20$ and the loss 106, and the difference $I_5-W$ is unchanged since the reduced radius-four difference is zero. This proves the claimed maximum for this class at every length $n\ge13$.

### The unrestricted maximum for large lengths

A maximal common word is one that admits no extension in the subsequence order. Every common word of length $n-5$ extends to a maximal one of length $n-3$, $n-4$ or $n-5$. The latter two layers contain at most 70 and 252 words, respectively, by Sun–Ge Lemmas 3.3 and 3.5. If $I_3\le19$, even counting coordinate deletions and ignoring overlaps gives
$$
I_5\le19\binom{n-3}{2}+70(n-4)+252.
$$
This is less than $W(n)$ for $n\ge395$, since its difference from $W(n)$ is $-n^2/2+399n/2-928$, negative at 395 and decreasing thereafter. [Sun–Ge, Lemmas 3.3 and 3.5](https://arxiv.org/html/2606.25822v1#S3)

Now suppose $I_3=20$. By the saturated-suffix argument every length-$(n-5)$ common word is obtained by deleting two bits from one of the 20 longest common words. Let $K$ be the larger number of equal adjacencies of the two input words, so they have minimum run count $n-K$. Deleting bits never increases the run count. For a longest word of length $n-3$ with $r$ runs, deleting from two distinct runs gives at most $\binom r2$ distinct outputs, and deleting twice from one run gives at most $n-3-r$ additional outputs because that bounds the number of nonsingleton runs. The sum is nondecreasing in $r\ge1$. Thus with $R=n-\max(3,K)$,
$$
I_5\le 20\left(\binom R2+n-3-R\right). \tag{1}
$$
In particular, for $K\ge10$ and $n\ge32$, use $R=n-10$ in the upper bound. The resulting difference from $W(n)$ is $-14n+226<0$.

It remains to consider $K\le9$ and a strict radius-four deficit. Each boundary between jointly alternating intervals uses an equal adjacency in at least one word. There are at most $2K+1$ intervals. If $n\ge30{,}022$, at least one interval is longer than 32. Shorten every such interval to 32, obtaining length $32\le m\le32(2K+1)$ with the same $K$. Its radius-four deficit is the same positive integer as the original pair's, since both radius-four coefficients change by $20(n-m)$ during extension. By (1) at length $m$ and the transfer, with $R_m=m-\max(3,K)$,
$$
I_5(n)-W(n)
\le 20\left(\binom{R_m}{2}+m-3-R_m\right)-W(m)-(n-m).
$$
For each $0\le K\le9$, the quantity $m+20(\binom{R_m}{2}+m-3-R_m)-W(m)$ is linear increasing in $m$ with slope $187-20\max(3,K)$. Substitution at $m=32(2K+1)$ gives the row below.

| $K$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Sufficient $n$ | 3,170 | 11,298 | 19,426 | 27,554 | 30,022 | 29,950 | 27,338 | 22,186 | 14,494 | 4,262 |

The largest entry is 30,022. All remaining admissible pairs at those lengths have $I_3=20$ and loss 106, so the loss-106 bound applies. The explicit witness attains $W(n)$ and completes the proof.

