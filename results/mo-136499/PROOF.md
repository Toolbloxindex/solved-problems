# Exact probability of no common proper nonempty subsum in two random cycle types

## Source and exact scope

Igor Rivin’s MathOverflow problem asks for the probability that two random partitions of the same integer $n$ have no equal subset sums. It specifies the cycle type of a random permutation as the preferred distribution and also welcomes other distributions. [Partial sums of partitions](https://mathoverflow.net/questions/136499)

Statement credited to @SenhorVazquez. The Lean statement is from the upstream repository at commit `540c54e8578f098cca22c97d1ef01df2b235c4fb`.

With unrestricted selections, the probability asked for is zero because selecting all parts gives both partitions the sum $n$. Empty selections also give both partitions the sum $0$ when allowed.

The theorem is a supporting result for the problem. For every positive integer $n$, draw two independent uniform permutations of $n$ points and record their cycle lengths, including each fixed point as a part of length one. The formula adds the joint probabilities of the ordered cycle-type pairs that have no common sum strictly between $0$ and $n$. Each occurrence of a repeated length can be selected separately.

**Theorem.** For every integer $n\ge 1$, let $S_n$ be the group of permutations of $X=\{0,\ldots,n-1\}$, and let $\mathcal P(n)$ be the set of partitions of $n$. For $p\in\mathcal P(n)$ write $m_k(p)$ for the multiplicity of the part $k$ and put
$$
z(p)=\prod_{k:\,m_k(p)>0} k^{m_k(p)}m_k(p)!.
$$
Write $p\sim q$ if there exist submultisets $a\le p$ and $b\le q$ with $0<\sum a=\sum b<n$. Define $E_n$ to be the set of ordered pairs $(\sigma,\tau)\in S_n^2$ for which there are no subsets $A,B\subseteq X$ satisfying $\sigma(A)=A$, $\tau(B)=B$, and $0<|A|=|B|<n$. Then, as an equality of rational numbers,
$$
\frac{|E_n|}{(n!)^2}
=
\sum_{\substack{p,q\in\mathcal P(n)\\ p\not\sim q}}
\frac{1}{z(p)z(q)}.
$$

## Proof

### Invariant subsets and part selections

Fix $n\ge 1$. For $\sigma\in S_n$, let $M_\sigma$ be the multiset of lengths of its nontrivial cycles and set $r_\sigma=n-\sum M_\sigma$. The Mathlib cycle decomposition identifies $\sum M_\sigma$ with the size of the support of $\sigma$, the set of points it moves. Thus $r_\sigma$ counts the fixed points. The full partition $P(\sigma)$ consists of $M_\sigma$ together with $r_\sigma$ copies of $1$. Its parts are positive and sum to $n$ since $M_\sigma$ has total at most $n$ and its entries are at least $2$. Lean uses `decide` to verify the natural-number comparison $0<2$.

Index one block by each nontrivial cycle factor and one by each fixed point. The block of a factor is its support, and the block of a fixed point is its singleton. The cycle factors have pairwise disjoint supports and agree with $\sigma$ on their supports. Each block is closed under $\sigma$, since a cycle factor preserves its support and a fixed point maps to itself. Two different fixed points have disjoint singleton blocks, and a point in a cycle factor’s support is moved by $\sigma$, so no singleton block meets a factor’s block. The multiset of block sizes is exactly $P(\sigma)$, with one entry per block.

For any nonnegative integer $k$, a $\sigma$-invariant subset of size $k$ exists exactly when some submultiset of $P(\sigma)$ sums to $k$. To prove the forward implication, let $A$ satisfy $\sigma(A)=A$. Then $A$ is closed under both $\sigma$ and $\sigma^{-1}$, the latter by taking the preimage in $A$ of each of its points. Iterating in either direction puts every point in the same cycle as a member of $A$ inside $A$. Every moved point of $A$ therefore lies in a cycle block wholly contained in $A$, and every fixed point of $A$ lies in its singleton block. Taking all blocks contained in $A$ gives a disjoint union equal to $A$. Their sizes form a submultiset of $P(\sigma)$ with sum $|A|$.

Conversely, let $b\le P(\sigma)$ sum to $k$. A submultiset of the image of a multiset under a map lifts to a submultiset of the original multiset. The proof proceeds by induction on the original multiset. For an empty original multiset the selection is empty. Otherwise, take one entry of the original multiset. If its image occurs in the required submultiset, delete one occurrence of that image and apply induction to the remaining entries, then restore the selected entry. If its image is absent, discard the entry and apply induction, since the multiplicities of all other image values are unchanged. Apply this to the map from block indices to block sizes. The original index multiset has no repetitions, so the selected submultiset gives a set of indices. Their blocks have disjoint union of size $k$. The union is closed under $\sigma$, and its image under the injective map $\sigma$ has the same cardinality, so the image equals the union.

Applying this equivalence to $\sigma$ and $\tau$ at the same size $k$, with $0<k<n$, gives $(\sigma,\tau)\in E_n$ exactly when $P(\sigma)\not\sim P(\tau)$.

### Counting a full cycle type

For a partition $p$, let $C(p)$ count the permutations $\sigma$ with $P(\sigma)=p$. First, every partition occurs. Let $M$ be the multiset obtained from $p$ by deleting its ones. Its parts are at least $2$, and their sum is $n-m_1(p)\le n$. Under these hypotheses, Mathlib’s count for permutations of prescribed nontrivial cycle type says that their number multiplied by
$$
\left(n-\sum M\right)!\left(\prod_{j\in M} j\right)
\prod_{j:\,m_j(M)>0} m_j(M)!
$$
equals $n!$. Here the middle product includes each occurrence in $M$, and $m_j(M)$ counts those occurrences. The number of permutations is therefore positive. Any such permutation has $n-\sum M=m_1(p)$ fixed points, so its full partition is $p$.

Choose a permutation $\sigma$ with $P(\sigma)=p$. Filtering out the ones recovers $M_\sigma$, and $M_\sigma$ also determines the number of ones. Hence a permutation has full partition $p$ exactly when it has the same nontrivial cycle type as $\sigma$. Mathlib’s conjugacy criterion identifies this set with the conjugacy class of $\sigma$. Its conjugacy-class counting theorem gives the class size times the displayed factor for $M=M_\sigma$ equal to $n!$. That factor is $z(p)$. The contribution at $1$ is $r_\sigma!$, which equals $1$ if there are no ones, and the factors $j^{m_j(p)}$ for $j\ge 2$ give exactly the product of the entries of $M_\sigma$. Thus $C(p)z(p)=n!$. Both denominators are nonzero, since $n!>0$ and the equality forces $z(p)>0$. Dividing over the rationals yields $C(p)/n!=1/z(p)$.

### Grouping ordered pairs

Count $E_n$ by summing its indicator over all ordered pairs of permutations. The indicator depends only on the two full partitions by the invariant-subset equivalence. Group the first permutation by its full partition $p$ and the second by its full partition $q$. The indicator is constant on each group of $C(p)C(q)$ ordered pairs, with value $1$ if $p\not\sim q$ and $0$ otherwise. Division by $(n!)^2$ makes the contribution of a retained group $(C(p)/n!)(C(q)/n!)=1/(z(p)z(q))$. This gives the claimed sum. The left side is a probability because there are $n!$ permutations and the two draws are independent and uniform.

## Lean statements

- `OMA.S_mo_136499.ShareFixedSize` expresses the existence of invariant subsets of the same cardinality strictly between $0$ and $n$. `OMA.S_mo_136499.ShareSubsum` expresses the corresponding condition for submultisets of partition parts.
- `OMA.S_mo_136499.cycleTypeWeight` defines $1/z(p)$. `OMA.S_mo_136499.partitionProbability` sums the products of those weights over ordered partition pairs, assigning zero to pairs with a common proper nonempty subsum.
- The private lemma `OMA.Mo136499.submap` lifts submultisets through a map with their multiplicities. The private declarations `OMA.Mo136499.fullPartition`, `OMA.Mo136499.invariant_card_iff`, and `OMA.Mo136499.share_iff` construct the full cycle partition, identify invariant cardinalities with subsums, and identify the two sharing predicates.
- The private declarations `OMA.Mo136499.partition_surj`, `OMA.Mo136499.denom_partition`, `OMA.Mo136499.weight_eq_card`, and `OMA.Mo136499.sum_partition_fibers` establish that every partition occurs, rewrite the weight denominator in cycle-counting form, identify each weight with the fraction of permutations of that type, and regroup finite sums by the values of a map.
- Mathlib’s `Equiv.Perm.card_of_cycleType_mul_eq` counts permutations of a prescribed nontrivial cycle type under the part and total-size conditions. Its `Equiv.Perm.isConj_iff_cycleType_eq` characterizes conjugacy by cycle type, and `Equiv.Perm.card_isConj_mul_eq` gives the conjugacy-class count in product form.
- `OMA.S_mo_136499.main` states the rational probability identity for every positive $n$. `OMA.solution` proves that statement.

[Lean statement](statement.lean) · [Lean proof](proof.lean)
