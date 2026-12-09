# Permutations one inversion above the minimum for Robinson–Schensted shapes with column heights at least two

For every shape with $M$ columns of heights at least two, the number of permutations one inversion above the minimum is $2(M-1)$ times the number of distinct orderings of the column heights.

The result proves the excess-one case of Arvind Ayyer and Naya Banerjee's Conjecture 2.1. Their published Theorem 2.2 gives the two-column equality and Theorem 2.3 gives an all-width lower bound. The general equality at larger admissible excess remains open. [Theorem 2.2](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP1.pdf#page=3) · [Theorem 2.3 and Conjecture 2.1](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP1.pdf#page=4) · [Hohlweg's minimum, Theorem 1.1 and §2](https://arxiv.org/pdf/math/0304059v4#page=2)

## Proof

For a permutation $\pi$, let $e(\pi)$ denote its inversion number minus the minimum $b(\lambda)=\sum_j\binom{\lambda'_j}{2}$ for its Robinson–Schensted shape $\lambda$, where $\lambda'_j$ is the height of column $j$. Let $M(\pi)$ count its columns and $c(\pi)$ count its direct-sum components. The component bound states that $e(\pi)\ge M(\pi)-c(\pi)$.

Writing $M$ for the width of $\lambda$, the conjectured count $w_\lambda^d$ at excess $d$ is $p_{2(M-1)}(d)\binom{M}{m_1,\ldots,m_k}$, where $p_a(d)$ counts partitions with $a$ colors per part size and the $m_i$ are the multiplicities of the distinct column heights. A partition of zero is unique even with zero colors. For an integer $D\ge0$, if the formula holds through degree $D$ for shapes of width at most $D+1$ whose shortest column has height greater than $D$, then it holds through degree $D$ for all shapes with shortest column height greater than $D$.

### The component bound

For permutations $\alpha$ of length $a$ and $\beta$ of length $b$, the direct sum $\alpha\oplus\beta$ is $\alpha$ followed by $\beta$ with each entry increased by $a$. A cut occurs after position $i$ if all entries through that position are smaller than the entries after it. Taking all cuts gives a unique factorization into nonempty direct-sum components. We use the same terminology for a word of distinct letters, by replacing its letters with their ranks.

The insertion tableau of $\alpha\oplus\beta$ is obtained by concatenating, row by row, the tableau of $\alpha$ with the shifted tableau of $\beta$. Indeed, during insertion of the shifted letters of $\beta$, every carried letter is larger than every entry of $\alpha$, so the bumps affect only the $\beta$ portions of the rows. Hence the row lengths add, and the column heights of the whole shape are the multiset union of the component column heights. Inversions also add under direct sums, so excess adds.

Append a letter $x$ to a word $v$ of distinct letters. Let $A$ be the number of old letters greater than $x$, and let $r$ be the number of old entries bumped before the new cell is appended in row $r+1$. The statistic $b$ equals the sum over cells of their row index minus one, so the excess increases by $A-r$. In particular, excess is nondecreasing since the $r$ bumped letters are distinct old letters greater than $x$.

Let $L$ be the number of old components from the first component containing a letter greater than $x$ to the end of $v$. Set $L=0$ if all old letters are smaller than $x$. Every cut before this suffix remains, and every cut after its first component begins is destroyed. More explicitly, among the endpoints of the old components, exactly the first $c(v)-L$ still have all preceding letters smaller than $x$. A prefix that failed to be a cut before the insertion still fails afterwards. Thus the number of components changes by $1-L$, including the case $v$ is empty.

If $r=0$, the width increases by one and $A\ge L$. The increase in excess is therefore at least the increase in $M-c$, which is $L$. If $r>0$, the width stays fixed. All but the first of the $L$ affected components consist entirely of letters greater than $x$. Each such component has a letter in the first tableau row. If the first bumped letter belongs to the first affected component, these $L-1$ letters are untouched, because insertion visits the first row only once. If the first bumped letter belongs to a later component, at most one of the $L-1$ first-row witnesses is bumped, and at least one letter greater than $x$ in the first affected component is untouched: every subsequent bump carries a larger letter than the first bumped letter. In either case, $A-r\ge L-1$, the increase in $M-c$. Starting with the empty word, for which $e=M=c=0$, proves the component bound.

### The width reduction and the one-inversion formula

Fix $D$. Use a multiset $H$ of column heights, all greater than $D$, and write $F_H(q)$ for the excess generating polynomial of all permutations whose shape has column multiset $H$. Write $I_H(q)$ for the corresponding polynomial restricted to direct-sum indecomposable permutations. We compare coefficients in degrees $0,\ldots,D$.

The candidate polynomial in these degrees has a direct counting model. Put the elements of $H$ in a sequence, with equal heights indistinguishable. At each gap between consecutive heights choose an ordered pair of ordinary partitions, either of which may be empty. The total size of the partitions is the degree. Each sequence supplies $2(|H|-1)$ independent partition slots, giving the conjectured coefficients. Write $G_H$ for this generating series and $J_H$ for its restriction in which no gap has both partitions empty.

The permutations counted by $F_H$ factor uniquely into an ordered sequence of indecomposable permutations. The decorated sequences counted by $G_H$ factor uniquely by cutting at each gap where both partitions are empty. In both cases the factors carry an ordered sequence of nonempty height multisets whose multiset union is $H$, and the degrees add. Consequently
$$
 F_H=\sum_{(H_1,\ldots,H_s)}\prod_{i=1}^{s}I_{H_i},
 \qquad
 G_H=\sum_{(H_1,\ldots,H_s)}\prod_{i=1}^{s}J_{H_i},
$$
with each sum over ordered multiset decompositions of $H$. Repeated heights need no labels, and these decompositions carry no multiplicity factors.

For $|H|\le D+1$, the assumed equality $F_H=G_H$ through degree $D$ gives $I_H=J_H$ through degree $D$ by induction on $|H|$. In the sums, every term with $s>1$ uses strictly smaller multisets, and the sole term with $s=1$ is the indecomposable polynomial or series. For $|H|>D+1$, the component bound shows that $I_H$ has no terms in those degrees. The same holds for $J_H$, since every one of its $|H|-1$ gaps contributes at least one. Thus $I_H$ and $J_H$ agree through degree $D$ for every $H$. The same product formulas give the agreement of $F_H$ and $G_H$, proving the width reduction.

For $D=1$, the hypotheses of the width reduction hold. A one-column shape contains just the decreasing permutation, and Ayyer and Banerjee prove the desired formula for two columns whenever the excess is less than the smaller height. Both needed degrees are covered because the shorter height is at least two. The degree-one term of a decorated sequence chooses one gap and one of its two partition slots, giving the excess-one formula. [Ayyer and Banerjee, Theorem 2.2, p. 3](https://ecajournal.haifa.ac.il/Volume2022/ECA2022_S4PP1.pdf#page=3).

## Verification

The written proof has received independent machine review. OpenAI Codex (GPT-6 family) assisted with the proof, code and exposition, and a separate Codex session reviewed the proof and ran an independent finite check. Human expert and Lean verification are pending. [Replay instructions](REPLAY.md)
