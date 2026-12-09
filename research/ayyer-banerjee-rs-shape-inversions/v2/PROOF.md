# Counting permutations of fixed Robinson–Schensted shape with inversion excess below the shortest column height

Tomás Correia · Independent researcher · www.tomdco.com

9 December 2026 · Version 2.0

## Abstract

Fix a nonempty Robinson–Schensted shape and a nonnegative integer smaller than its shortest column height. The number of permutations of that shape with this many inversions above the minimum is the number of distinct orderings of the column heights times the number of colored partitions of the excess, with two colors for each gap between consecutive columns. With zero colors, only the empty partition is counted. This proves the counting conjecture of Ayyer and Banerjee. We recover the column heights as lengths of decreasing piles and encode the piles by two words whose inversion numbers add to the excess. We also prove that the excess of any permutation is at least its number of columns minus its number of direct-sum components, the factors obtained by cutting wherever every preceding entry is smaller than every subsequent entry. This reduces the counting problem at fixed excess to bounded width. The written proofs have received independent machine review.

## 1. Introduction

Hohlweg found the minimum inversion number at fixed Robinson–Schensted shape and showed that it is attained precisely by layered permutations, which are concatenations of decreasing blocks on successive intervals of values. Han gave a proof using Viennot's shadow diagrams. Ayyer and Banerjee posed the counting conjecture in 2017, with the journal version appearing online in 2021. They proved the two-column formula and an all-width lower bound, then conjectured that the lower bound is an equality whenever the inversion excess is smaller than the shortest column height. Version 1.0 of this paper proved the excess-one equality and reduced each bounded range of excess to bounded width. [Hohlweg, Theorem 1.1 and §2](https://arxiv.org/pdf/math/0304059v4#page=2). [Han, Theorem 1 and §2](https://irma.math.unistra.fr/~guoniu/papers/p37minperm.pdf). [Ayyer and Banerjee, Theorems 2.2–2.3 and Conjecture 2.1](https://doi.org/10.54550/ECA2022V2S4PP1). [Correia, Theorems 1–2 and Corollary 3, 9 December 2026](https://doi.org/10.5281/zenodo.25002063).

For a nonempty partition $\lambda$, let $h_1,\ldots,h_M$ be its column heights, let $s=\min_i h_i$, and let $m_1,\ldots,m_k$ be the multiplicities of its distinct column heights. Put $b(\lambda)=\sum_i\binom{h_i}{2}$ and let $w_\lambda^d$ count the permutations of shape $\lambda$ with $b(\lambda)+d$ inversions. For $c\geq 0$, let $p_c(d)$ count partitions of $d$ whose parts come in $c$ colors, with the empty partition counted once and $p_0(d)=0$ for $d>0$. Write $\operatorname{inv}(w)$ for the number of inverted pairs of positions of a word $w$.

**Theorem 1.** For every nonempty $\lambda$ and every integer $0\leq d<s$,
$$
w_\lambda^d=\binom{M}{m_1,\ldots,m_k}\,p_{2(M-1)}(d).
$$

**Theorem 2.** Fix $\lambda$ and $d$ as in Theorem 1. The permutations counted by $w_\lambda^d$ are in bijection with triples $(\mathbf a,U,V)$, where $\mathbf a=(a_1,\ldots,a_M)$ is a distinct ordering of the column heights, and $U,V$ are words on $1,\ldots,M$ in which each letter $i$ occurs $a_i$ times in each word and $\operatorname{inv}(U)+\operatorname{inv}(V)=d$. To recover the permutation, place the values labeled $i$ by $V$, in decreasing order, into the positions labeled $i$ by $U$.

For a nonempty permutation $\pi$, write $\operatorname{sh}(\pi)$ for its shape, $e(\pi)=\operatorname{inv}(\pi)-b(\operatorname{sh}(\pi))$ for its excess, and $M(\pi)$ for its number of columns. A direct-sum cut is a cut between consecutive positions for which every entry before the cut is smaller than every entry after it. Cutting at every such position gives $c(\pi)$ nonempty direct-sum components.

**Theorem 3.** Every nonempty permutation $\pi$ satisfies
$$
e(\pi)\geq M(\pi)-c(\pi).
$$

**Theorem 4.** Fix an integer $D\geq 0$. Suppose the formula of Theorem 1 holds through degree $D$ for every shape of width at most $D+1$ and shortest column greater than $D$. Then it holds through degree $D$ for every shape with shortest column greater than $D$.

**Corollary 5.** If the shortest column of $\lambda$ has height at least two, then
$$
w_\lambda^1=2(M-1)\binom{M}{m_1,\ldots,m_k}.
$$

We prove the bijection by passing to the word bumped out of the first row in Robinson–Schensted insertion. On both label words this operation deletes the first occurrence of each label. The deletion strictly lowers the number of label inversions when there is a positive excess. An induction recovers the decreasing piles from the shorter word. The count follows from the inversion generating function of words with prescribed multiplicities. For the component bound, we compare the changes in excess, width and surviving cuts when a letter is appended. Factoring both permutations and decorated height sequences then gives the width reduction and a deduction of the excess-one formula from the published two-column case.

## 2. Label words and the first row

Schensted called the subsequences produced by first-row insertion basic subsequences. The two label words encode the recording and insertion piles in Burstein and Lankham's extended patience sorting. Dukes and Mullins count the bumps from each row by the number of cells below it. Here we track inversion excess during first-row deletion. Our contribution is to show that under the excess bound the pile sizes match the Robinson–Schensted columns and the two words range freely subject to their total inversion number. [Schensted, p. 183](https://sites.math.washington.edu/~billey/classes/561.fall.2019/articles/schensted.1961.pdf#page=5). [Burstein and Lankham, Algorithm 3.1 and Theorem 3.9](https://www.mat.univie.ac.at/~slc/s/s54Aburlank.pdf#page=11). [Dukes and Mullins, Proposition 5](https://doi.org/10.1007/s00026-024-00708-z).

For a word $w$ with distinct letters, its shape is that of its permutation of ranks. In Robinson–Schensted row insertion, insert a letter into the first row, replacing the leftmost larger letter and inserting that displaced letter into the next row. If there is no larger letter in a row, append the incoming letter there. Label each original entry by the column it enters in the first row. Thus an entry receives the label of the leftmost first-row position containing a larger entry, or of the new position if the row is extended. The entries of a given label form a decreasing subsequence, called a pile. There are as many piles as columns of the final shape.

The label of an entry is the maximum length of an increasing subsequence ending at that entry. Indeed, after any prefix, first-row entry $i$ is the smallest final letter of an increasing subsequence of length $i$ in the prefix. When a new letter $x$ enters position $i$, it extends a subsequence of length $i-1$, with the empty subsequence allowed. The previous smallest final letter at position $i$, when that position existed, is larger than $x$, so no subsequence of length $i+1$ can end at $x$. Replacing or extending the first row updates exactly the minimum for length $i$. This proves the assertion by induction.

For any partition of a distinct-letter word into labeled decreasing subsequences, let $U$ list the labels in order of position and let $V$ list them in order of increasing value. For each pair of entries of different labels, record whether the higher label precedes the lower in each of these two orders. The pair is an inversion of the distinct-letter word exactly when the higher label comes first in just one of the two orders. If $B$ pairs have the higher label first in both orders, and the subsequences have sizes $a_i$, then
$$
\operatorname{inv}(w)=\sum_i\binom{a_i}{2}+\operatorname{inv}(U)+\operatorname{inv}(V)-2B.
\tag{1}
$$
For first-row piles, $B=0$. Otherwise an earlier entry of higher label would be smaller than a later entry of lower label, so it could extend its increasing subsequence to the later entry, contradicting the description of the labels.

Write $w^-$ for the letters bumped out of the first row, in chronological order. Insertion into the rows below the first processes exactly $w^-$, so its shape is obtained from the shape of $w$ by deleting the first row. If a pile contains $x_1>x_2>\cdots>x_a$ in chronological order, then $x_j$ is bumped out when $x_{j+1}$ arrives, for $1\leq j<a$. Thus the inherited position word $U^-$ and increasing-value word $V^-$ are obtained from $U,V$ by deleting the first occurrence of each label. This also covers a pile of size one. If a label word contains an inversion, the first occurrence of its higher label forms an inversion with the same lower entry. The deletion therefore strictly lowers the inversion count of any label word with a positive count, and weakly lowers it in every case.

Define $e(w)=\operatorname{inv}(w)-b(\operatorname{sh}(w))$, with excess zero for the empty word. When the first row is removed, both the shape baseline and the sum of the within-pile inversion counts decrease by $|w^-|$. In the baseline, each positive column height $h$ becomes $h-1$. In the pile sum, each size $a$ becomes $a-1$. Apply (1) to $w$ and to the inherited piles of $w^-$. This gives
$$
e(w)-e(w^-)=\operatorname{inv}(U)-\operatorname{inv}(U^-)
+\operatorname{inv}(V)-\operatorname{inv}(V^-)+2B^-,
\tag{2}
$$
where $B^-$ is the number of doubly reversed pairs in the inherited labeling. Thus $e(w)\geq e(w^-)$, and iteration proves $e(w)\geq 0$. The inequality is strict whenever $U$ or $V$ has an inversion. If both words are sorted, $w$ is a concatenation of decreasing blocks, with all entries of a block smaller than the entries of every later block. Its column heights are its block lengths in decreasing order. To see this, each block grows its own segment of the insertion tableau, since its letters and all letters it bumps are larger than the entries in earlier blocks. Each block contributes one cell to each row through its length. The only inversions are within blocks, so $e(w)=0$. Conversely, if $e(w)=0$, (2) forces both label words to be sorted.

For example, consider $w=(3,2,7,6,1,5,4)$, of column heights $4,3$ and excess two. Its position and value words are $1122122$ and $1112222$. The bump word is $(3,7,2,6,5)$ with inherited words $12122$ and $11222$. Equation (2) records the loss of one inversion.

## 3. Recovering the piles

Suppose a word is partitioned into $M$ decreasing subsequences and that the number of inversions joining different subsequences is smaller than the length of every subsequence. In each subsequence there is an entry incident to none of these inversions, since any such inversion uses at most one entry in that subsequence. Choose one such entry in each. The chosen entries form an increasing subsequence in position order, so every partition into at most $M$ decreasing subsequences must put them in different subsequences. No remaining entry can share a subsequence with a chosen entry from a different original subsequence. The partition into at most $M$ decreasing subsequences is therefore unique as an unordered partition.

We now show that if $e(w)<s$, with $s$ the shortest column height of $\operatorname{sh}(w)$, then the first-row pile sizes are the column heights in some order. We induct on length. If $e(w)=0$, the result follows from the sorted-word case in §2. Otherwise $s\geq 2$. At least one of $U,V$ has an inversion, so (2) gives $0\leq e(w^-)\leq e(w)-1<s-1$. The shape of $w^-$ still has $M$ columns, with each height reduced by one. By induction the first-row piles of $w^-$ have those reduced heights. Their cross inversions total $e(w^-)$ because their internal inversions sum to the shape baseline. The uniqueness argument now applies to $w^-$. Its inherited piles give a partition into at most $M$ decreasing subsequences. They must be exactly the first-row piles of $w^-$ as an unordered partition. In particular every original pile contributed to $w^-$, and restoring one entry to each yields the desired multiset of sizes. Applying (1) with $B=0$ now shows $\operatorname{inv}(U)+\operatorname{inv}(V)=e(w)$. This constructs the forward map in Theorem 2. The two words determine $w$ by matching each pile's positions to its values in decreasing order.

## 4. Reconstructing the permutation

Take any two words $U,V$ with common positive multiplicities $a_1,\ldots,a_M$ and total inversion number $d<\min_i a_i$. Construct the permutation as in Theorem 2. We check that the supplied labels are its first-row labels and that its column heights are the supplied multiplicities.

There is no pair with the higher label first in both words. Indeed, if an entry of lower label $i$ is the $r$th occurrence of $i$ in $U$, it is the $(a_i+1-r)$th occurrence in $V$, by the decreasing matching. A higher label preceding this entry in both words creates at least $a_i-r+1$ inversions in $U$ and at least $r$ in $V$, for a total of at least $a_i+1$, which exceeds $d$. By (1) the constructed piles consequently have exactly $d$ cross inversions. In particular, as in §3, each pile has an entry incident to no cross inversion.

An increasing pair has strictly increasing labels. Entries within a pile decrease, and a pair with higher label first in position order either forms an inversion in the permutation or has the higher label first in both words. The latter possibility was excluded. Also, the chosen entry in each pile is earlier and smaller than every entry of higher label. For such a pair the position and value orders agree because there is no cross inversion, and they cannot both put the higher label first. It follows that the longest increasing subsequence ending at any entry of label $i$ has length exactly $i$. The upper bound follows from strict increase of labels, and for the lower bound use the chosen entries of labels $1,\ldots,i-1$ and then the given entry. Thus these are the first-row labels.

To check the shape, induct on the common word length. When $d=0$ the two words are sorted, and the layered case in §2 gives the shape. When $d>0$, all $a_i\geq 2$. The words for the bump word, with inherited labels, have multiplicities $a_i-1$ and total inversion number at most $d-1<\min_i(a_i-1)$. Their decreasing matching reconstructs the standardized bump word. By induction its column heights are the $a_i-1$ in decreasing order. Since the permutation has $M$ first-row piles and the bump word gives the rows below the first, the original column heights are the $a_i$ in decreasing order. Its excess is $d$ by (1). This proves Theorem 2.

## 5. Counting the label words

Put $n=\sum_i a_i$ and $(q)_t=\prod_{j=1}^t(1-q^j)$, with $(q)_0=1$. The inversion enumerator of words with multiplicities $\mathbf a$ is
$$
F_{\mathbf a}(q)=\frac{(q)_n}{\prod_i(q)_{a_i}}.
\tag{3}
$$
To see this, ending in label $i$ adds $\sum_{j>i}a_j$ inversions to the shorter word. Induct on $n$, dropping terms with $a_i=0$. Substituting (3) for the shorter words reduces the recurrence to
$$
\sum_i q^{\sum_{j>i}a_j}(1-q^{a_i})=1-q^n,
$$
which telescopes.

For $d<\min_i a_i$ each factor $(q)_{a_i}$ and the numerator $(q)_n$ agree with $\prod_{j\geq 1}(1-q^j)$ through degree $d$. Their constant terms are one. Thus the coefficient of $q^d$ in $F_{\mathbf a}(q)^2$ is the coefficient in $\prod_{j\geq 1}(1-q^j)^{-2(M-1)}$, which is $p_{2(M-1)}(d)$ by the colored-partition generating function. Theorem 2 counts one such collection of word pairs per distinct ordering of the heights. There are $M!/\prod_i m_i!$ such orderings. This proves Theorem 1.

Ayyer and Banerjee construct an injection from pairs of a minimal permutation and a jump partition of size $d$ into the permutations counted by $w_\lambda^d$. The injection is onto in the range of Theorem 1 because its domain and target have the same size. [Ayyer and Banerjee, proof of Theorem 2.3, pp. 9–10](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP1.pdf#page=9).

## 6. The component inequality

For permutations $\alpha$ of length $a$ and $\beta$ of length $b$, the direct sum $\alpha\oplus\beta$ is $\alpha$ followed by $\beta$ with each entry increased by $a$. A cut occurs after position $i$ if all entries through that position are smaller than the entries after it. Taking all cuts gives a unique factorization into nonempty direct-sum components. We use the same terminology for a word of distinct letters, by replacing its letters with their ranks.

The insertion tableau of $\alpha\oplus\beta$ is obtained by concatenating, row by row, the tableau of $\alpha$ with the shifted tableau of $\beta$. Indeed, during insertion of the shifted letters of $\beta$, every carried letter is larger than every entry of $\alpha$, so the bumps affect only the $\beta$ portions of the rows. Hence the row lengths add, and the column heights of the whole shape are the multiset union of the component column heights. Inversions also add under direct sums, so excess adds.

Append a letter $x$ to a word $v$ of distinct letters. Let $A$ be the number of old letters greater than $x$, and let $r$ be the number of old entries bumped before the new cell is appended in row $r+1$. The statistic $b$ sums the row index minus one over the cells, so the excess increases by $A-r$. In particular, excess is nondecreasing since the $r$ bumped letters are distinct old letters greater than $x$.

Let $L$ be the number of old components from the first component containing a letter greater than $x$ to the end of $v$. Set $L=0$ if all old letters are smaller than $x$. Among the endpoints of the old components, exactly the first $c(v)-L$ still have all preceding letters smaller than $x$. A prefix that failed to be a cut before the insertion still fails afterwards. Thus the number of components changes by $1-L$, including the case $v$ is empty.

If $r=0$, the width increases by one and $A\ge L$. The increase in excess is therefore at least the increase in $M-c$, which is $L$. If $r>0$, the width stays fixed. All but the first of the $L$ affected components consist entirely of letters greater than $x$. Each such component has a letter in the first tableau row. If the first bumped letter belongs to the first affected component, these $L-1$ letters are untouched, because insertion visits the first row only once. If the first bumped letter belongs to a later component, at most one of the $L-1$ first-row witnesses is bumped, and at least one letter greater than $x$ in the first affected component is untouched: every subsequent bump carries a larger letter than the first bumped letter. In either case, $A-r\ge L-1$, the increase in $M-c$. Starting with the empty word, for which $e=M=c=0$, proves Theorem 3.

## 7. The width reduction and the excess-one formula

Fix $D$. Use a multiset $H$ of column heights, all greater than $D$, and write $F_H(q)$ for the excess generating polynomial of all permutations whose shape has column multiset $H$. Write $I_H(q)$ for the corresponding polynomial restricted to direct-sum indecomposable permutations. We compare coefficients in degrees $0,\ldots,D$.

The candidate polynomial in these degrees has a direct counting model. Put the elements of $H$ in a sequence, with equal heights indistinguishable. At each gap between consecutive heights choose an ordered pair of ordinary partitions, either of which may be empty. The total size of the partitions is the degree. Each sequence supplies $2(|H|-1)$ independent partition slots, giving the conjectured coefficients. Write $G_H$ for this generating series and $J_H$ for its restriction in which no gap has both partitions empty.

The permutations counted by $F_H$ factor uniquely into an ordered sequence of indecomposable permutations. The decorated sequences counted by $G_H$ factor uniquely by cutting at each gap where both partitions are empty. In both cases the factors carry an ordered sequence of nonempty height multisets whose multiset union is $H$, and the degrees add. Consequently
$$
 F_H=\sum_{(H_1,\ldots,H_s)}\prod_{i=1}^{s}I_{H_i},
 \qquad
 G_H=\sum_{(H_1,\ldots,H_s)}\prod_{i=1}^{s}J_{H_i},
$$
with each sum over ordered multiset decompositions of $H$. Repeated heights need no labels, and these decompositions carry no multiplicity factors.

For $|H|\le D+1$, the assumed equality $F_H=G_H$ through degree $D$ gives $I_H=J_H$ through degree $D$ by induction on $|H|$. In the sums, every term with $s>1$ uses strictly smaller multisets, and the sole term with $s=1$ is the indecomposable polynomial or series. For $|H|>D+1$, Theorem 3 shows that $I_H$ has no terms in those degrees. The same holds for $J_H$, since every one of its $|H|-1$ gaps contributes at least one. Thus $I_H$ and $J_H$ agree through degree $D$ for every $H$. The same product formulas give the agreement of $F_H$ and $G_H$, proving Theorem 4.

For $D=1$, the hypotheses of Theorem 4 hold. A one-column shape contains just the decreasing permutation, and Ayyer and Banerjee prove the desired formula for two columns whenever the excess is less than the smaller height. The degree-one term of a decorated sequence chooses one gap and one of its two partition slots, giving Corollary 5. [Ayyer and Banerjee, Theorem 2.2, p. 3](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP1.pdf#page=3).

## References

- Arvind Ayyer and Naya Banerjee, *The Number of Inversions of Permutations With Fixed Shape*, Enumerative Combinatorics and Applications 2 (2022), no. 4, S4PP1. [Journal article](https://doi.org/10.54550/ECA2022V2S4PP1). [Preprint v2, Conjecture 2.4](https://arxiv.org/abs/1712.10122v2).
- Alexander Burstein and Isaiah Lankham, *Combinatorics of patience sorting piles*, Séminaire Lotharingien de Combinatoire 54A (2006), B54Ab. [Journal article](https://www.mat.univie.ac.at/~slc/s/s54Aburlank.pdf).
- Tomás Correia, *Permutations one inversion above the minimum for Robinson–Schensted shapes with column heights at least two*, version 1.0, 9 December 2026. [DOI](https://doi.org/10.5281/zenodo.25002063).
- Mark Dukes and Andrew Mullins, *A Bump Statistic on Permutations Resulting from the Robinson–Schensted Correspondence*, Annals of Combinatorics 29 (2025), 375–394. [Journal article](https://doi.org/10.1007/s00026-024-00708-z).
- Guo-Niu Han, *Note sur les permutations minimales*, European Journal of Combinatorics 26 (2005), no. 2, 245–249. [Author manuscript](https://irma.math.unistra.fr/~guoniu/papers/p37minperm.pdf).
- Christophe Hohlweg, *Minimal and maximal elements in two-sided cells of* $S_n$ *and Robinson–Schensted correspondence*, Discrete Mathematics 304 (2005), 79–87. [Journal article](https://doi.org/10.1016/j.disc.2005.06.012).
- Craige Schensted, *Longest increasing and decreasing subsequences*, Canadian Journal of Mathematics 13 (1961), 179–191. [Journal article](https://doi.org/10.4153/CJM-1961-015-3).

## Appendix: Verification
### Carried forward
| Source | Theorem | Location |
| --- | --- | --- |
| 10.5281/zenodo.25002063 | Theorem 1, component inequality | Theorem 3, §6, and **Direct-sum replay** below |
| 10.5281/zenodo.25002063 | Theorem 2, width reduction | Theorem 4, §7, and **Direct-sum replay** below |
| 10.5281/zenodo.25002063 | Corollary 3, excess-one count | Corollary 5, §7, and **Direct-sum replay** below |
| Earlier unpublished manuscript | Theorem 1, exact count | Theorem 1, §§2–5, and **Two-word replay** below |
| Earlier unpublished manuscript | Theorem 2, two-word bijection | Theorem 2, §§2–4, and **Two-word replay** below |

The results have deductive proofs. Separate OpenAI Codex sessions independently reviewed the proofs in the earlier drafts. The consolidated edition received independent machine review. The claim status is machine-reviewed only, with human expert and Lean verification pending. The following finite checks supplement the proofs.

**Direct-sum replay.** The prefix-rank census checks all 1,059 admissible shape and excess pairs of width at least three through permutation size 16. A Python checker enumerates all permutations through size eight and all tableau pairs for six control shapes. The independent growth-rule program checks all 4,037,913 nonempty permutations through size ten and their prefixes for the component inequality, and verifies the counts at 231 admissible pairs. These count checks sample the conclusion of the width reduction and the excess-one count. The factorization in §7 proves the reduction for every stated $D$. The [version 1.0 replay archive](https://zenodo.org/api/records/25002063/files/ayyer-banerjee-rs-shape-inversions-replay.tar.gz/content) has SHA-256 `3f840b661b54a4b4268c8e9367412378123e78246510a4ba8a09fc3093385875`.

**Two-word replay.** The Python checker enumerates all 46,233 nonempty permutations through size eight, covering 113 admissible shape and excess pairs. It also checks all 7,513 admissible word pairs for ten ordered height lists. An independent C++ program uses inverse Robinson–Schensted insertion on all pairs of standard tableaux of nine shapes, covering 4,892,344 permutations and 24 admissible shape and excess pairs. It compares the sets of word pairs with those generated by adjacent swaps, and the counts with the colored-partition coefficients.

**Replay commands.** Unpack the accompanying verification archive, ayyer-banerjee-rs-shape-inversions-replay.tar.gz, with SHA-256 `c6771bd83b49e6e8cb7de7acf567574376d14528f7ade55b864a1a9c01b9a9b7`. From the extracted directory, run the following commands.

```sh
sha256sum -c data/version-2.SHA256SUMS
bash replay-3.sh direct-sum
bash replay-3.sh two-word
```

The replay uses CPython 3.14.4 and GCC 15.2.0. It compares the output with the archived CSV counts, pair-test summaries and growth-rule counts byte for byte. The independent C++ builds enable the undefined-behavior and bounds sanitizers. On the Intel Core i5-10400 used for the earlier checks, the prefix-rank run used 0.08 user CPU seconds, and the Python two-word check used 9.41 CPU seconds.

**AI use.** OpenAI Codex (GPT-6 family) assisted with the proofs, code, review and exposition across separate sessions. Exact model variants were unavailable. The author takes responsibility for the content as published.

**Availability and citation.** Tomás Correia, *Counting permutations of fixed Robinson–Schensted shape with inversion excess below the shortest column height*, version 2.0, 9 December 2026. The [Zenodo concept record](https://doi.org/10.5281/zenodo.25002062) identifies the edition series. The [version 1.0 publication](https://doi.org/10.5281/zenodo.25002063) has its own citation DOI and source archive. Text and PDF are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verification code is under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
