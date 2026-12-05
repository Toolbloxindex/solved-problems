# A single critical triple for a 65-member counterexample to Frankl’s conjecture

2026-12-05 UTC · computer-assisted internal result · machine-reviewed only

**Theorem.** Suppose a union-closed family of 65 distinct finite sets has no element in 33 members. Normalize it by replacing a minimal member by the empty set if necessary, discarding unused points, and identifying equal occurrence columns. The normalized family $\mathcal F$ has rank **13** and maximum degree **32**. For each degree-32 point $t$, the avoiding family $\mathcal F_{-t}$ has maximum degree **17**. Any full maximal point $p$ attaining 17 in $\mathcal F_{-t}$ has full degree **32** and co-degree **15** with $t$. Thus the only critical rank/avoiding-maximum/co-degree triple is **$(13,17,15)$**. For any such pair $t,p$, no degree-32 point occurs in eight or more members of their 16-member 00 layer. This is a necessary configuration, not a proof at 65 or 66 members.

Here rank is the number of distinct nonempty columns, and full maximal means maximal by inclusion of occurrence columns in $\mathcal F$. A subscript $-x$ means avoiding $x$.

## 1. Setup and the promoted avoider

The unrestricted through-64 theorem [C] makes 65 a smallest counterexample. By [P, Lemmas 2.1–2.5] the normalization is valid, the maximum is 32, there are at least three points of that degree, and the disagreement of any two distinct full maximal columns is at least five. The ground-size bound [VZ] and the staircase lemma [P, Lemma 2.3] give $13\le d\le16$: any degree-32 avoider has 33 members and hence maximum degree at least 17 by [C]. Choose $t$ maximizing $b=\Delta(\mathcal F_{-t})$ over degree-32 points, and promote a point attaining this maximum to a full maximal $p$. Let $j$ be their co-degree. Then

$$17\le b\le33-d,\qquad d-1\le j\le32-b,$$

with full $00,10,01,11$ layer sizes $(33-b,32-j,b,j)$. There are 20 initial triples. Of the $j$ common-tag rows, $d-1$ are staircase members (full union $U$ and the avoiding tops $A_x$ for $x\ne t,p$); call the remaining ones exceptions. Write $G$ for the full 00 layer.

For size $n\ge2$ let $f(n)$ be the maximum of $\lceil n/2\rceil$ and Renaud's table entry at $\min(n-1,17)$ **nonempty** members [R, p. 282]; take $f(1)=0$. We use $f$ only at sizes through 64. It is a lower frequency bound: discard the empty member if present, and delete inclusion-minimal members among nonempty members as needed. Choose **any** full maximal $v$ with degree on $G$ at least $f(|G|)=8$; such a point exists by promotion. It is neither tag. Put $H=\mathcal F_{-v}$, $n=|H|\ge33$, and let $(g,a,z,e)$ be its tagged layer sizes in order. Use $r=\min(a,z)$, $s=\max(a,z)$ for the two private sizes, calling the layers $R,S$ in that order. Only one full staircase member belongs to $H$, namely $A_v$; it is the largest of its 11 rows. The cap

$$C=\begin{cases}b & n=33,\\33-d & n>33\end{cases}$$

follows respectively by choice of $t$ and full maximality of $v$. Necessary counts are

$$1\le g\le33-b-f(33-b),\quad 1\le e\le j-d+2,\quad a\le32-j,\quad z\le b,\quad \max(a,z)+e\le C,\quad g+a+z+e=n.$$

Both private layers are nonempty (in fact $r\ge33-g-C\ge5$). Normalize $H$ by retaining one representative of each distinct nonempty column, including the distinct tags. This preserves layer sizes, closure and frequencies.

## 2. Removing the exceptional columns

Call a coordinate a **hole** if any 11 row of $H$ omits it. Each hole has an avoiding top among the proper 11 rows: take the union of all rows avoiding it, which includes a 11 witness. These tops are distinct by [P, Lemma 2.3(a)], so there are at most $e-1$ holes. Every nonhole varying in $R$ occurs in every row of $S$ (otherwise a cross-union would omit it), as well as in all $e$ rows of 11. Thus the regular varying coordinates on $R$ have cap $k_R=C-s-e$ on $R$; symmetrically $k_S=C-r-e$ on $S$. Projecting away holes and constants leaves a union-closed family with at least $\lceil r/2^{e-1}\rceil$ distinct rows and cap $k_R$, giving a necessary inequality using $f$; the analogous bound holds for $s$.

If a tagged private layer has size greater than $2^{e-1}$, some nonhole varies there. Promote it to a full maximal point $w$: it is neither tag nor $v$, since the varying point occurs in both private layers of $H$. Its co-degree with the opposite tag is at least the opposite private size plus $e$ plus $d-2$, using the remaining shared staircase members outside $H$. In particular, if $a>2^{e-1}$ then $2(z+e+d-2)\le32+(b+j)-5$, using the disagreement bound; if $z>2^{e-1}$ then $2(a+e+d-2)\le64-5$.

For a more precise bound, let $D$ be the mask set of the 11 layer restricted to the holes. These masks distinguish all 11 rows, contain the full mask and are union-closed. For each hole its largest avoiding mask in $D$ exists, and these masks are distinct. A hole trace $u$ on either private layer must satisfy $u\vee D\subseteq D$, and every cross-OR of private traces must be in $D$. Checking this relation on at most three bits gives the admissible upper pairs $(q_R,q_S)$ of numbers of distinct private traces (`hole_shapes` in [the table checker](code/stage7_table.py)). In particular for $e=3$ the hole masks are either the chain $\{0,1,3\}$ or the incomparable shape $\{1,2,3\}$ up to relabeling. In the chain both sides use at most three traces. In the incomparable case at least one side omits zero, because otherwise a cross-union could have trace zero.

## 3. Finite bounds for private layers

Project a private layer onto its regular varying coordinates and normalize this projection, adjoining zero if absent. Each distinct nonzero projected mask has multiplicity $1$ to $q$ (at most the permitted number of hole traces); zero has multiplicity $0$ to $q$. Occurrence counts weighted by these multiplicities obey the cap $k$. For $0\le k\le5$ and $2\le q\le8$, the exact upper bounds for this **relaxation** are:

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Max size minus $q$ | 0 | 1 | 3 | 5 | 7 | 10 |

For one hole with $k=3,4,5$ the sharper bounds on the actual union-closed layer are respectively **6, 9, 10**. These come from the excluded thresholds $7,10,11$; a larger family would transfer down by deleting minimal members. For $k\le2$ use the preceding relaxation with $q=2$.

**Exhaustion and ranks.** For the weighted table and the exact lift search, the normalized regular projection with zero adjoined has size $N\le2k$ if nontrivial, by [C], and has maximum degree $\alpha\le k$. Its rank is at most $\alpha+1-f(N-\alpha)$ by the staircase, taking $f(1)=0$ as a harmless bound; also it is at most $N-1$ by the distinct staircase sets. For rank one the bounds are immediate. The Python search enumerates subsets of the cube at these ranks, checks union closure and distinct columns, and enumerates positive weights within the degree budgets. For the exact lift search, assign to each nonzero regular mask a nonempty subset of permitted hole traces, and to zero any subset, then check union closure in the product cube. These projections lose no row distinctions: equal regular columns on the projection agree on the original layer, and all holes are retained. The C++ version generates closed projections by forced forward unions in ascending numerical mask order. For cap six it uses a symmetry cut: in the lexicographically least sorted list of projected masks, a selected mask cannot use a higher rather than a lower bit of a previously equal-signature pair; swapping those bits would fix the prefix and lexicographically decrease the list. The one-hole upper thresholds also replay via a different split on the exceptional coordinate in Python. See [verification](data/stage7/VERIFICATION.md).

## 4. The exact two-hole cuts

The inequalities in §§1–3 give the [size table](data/stage7/tuples.txt). Three further types of $e=3$ rows disappear. Here “both” allows all four two-hole masks, “no zero” allows $\{1,2,3\}$, and “chain” allows $\{0,1,3\}$.

| $C;r,s$ | Exact obstruction |
|---|---|
| $19;11,12$ | The 11-row side at regular cap four needs all four traces by the weighted table. Its exact hole degrees are $(9,9)$. The 12-row side at regular cap five has no zero and hole degrees $(10,10)$. Both holes occur in two 11 rows (incomparable shape), so even without 00 their degrees are 21. |
| $20;11,13$ | The 11-row side is the same. The 13-row side has no zero and regular cap six. It cannot have hole cap nine on both holes, as would be needed after the 11-row side and the two joint hits per hole. |
| $20;12,12$ | Both sides have regular cap five. Neither can be a 12-row chain lift. In the incomparable shape a side without zero has degrees $(10,10)$; there is no 12-row lift allowing all traces with both hole degrees at most eight. |

These are exact lift searches at the parameters given, not verdicts from timeouts. The [table after applying them](data/stage7/tuples-after-private.txt) leaves exactly $(13,17,j)$ with $j\in\{13,14,15\}$. In particular, if $j\le14$, **every** choice of full maximal $v$ of $G$-degree at least eight gives $g=8$.

## 5. Transfer between all frequent 00 points: $j\le14$ is impossible

Suppose $j\le14$. Since $g=8$ for every such $v$, promotion gives cap eight on $G$. Its normalized rank is at most five by the staircase ($|G|=16$, $f(8)=4$), and at least four by cardinality. The rank-five cap-eight case is impossible by the small membership computation, checked both by direct mask enumeration and an LRAT replay. Thus $G$ is a four-cube on its distinct occurrence classes. Pick one full maximal point of each of its four degree-eight classes; promotion does not change these restricted columns because eight is the cap. Call these points $v_1,\ldots,v_4$. For $H=\mathcal F_{-v_i}$ the other three are independent on the 00 subcube of $H$ and survive as three distinct nonzero columns. Each $v_i$ misses at least one full exception because $e\ge2$ in the table. Any $v_k$ sharing a missed exception with $v_i$ is a hole in $H$.

If $j=13$, there is one full exception and all four points miss it. Each would see three holes rather than at most one. If $j=14$, there are two exceptions: no $v_i$ can miss both, or again it sees three holes rather than at most two. Each misses exactly one; no exception can be missed by three of the four as that would put two holes in a local $e=2$ layer. Thus the points split two and two. For each $v_i$, $e=2$ and the table gives $r=s=12$, $C=20$. The unique hole is the class of the other point missing the same exception. The other two points are nonholes occurring on the 00 subcube.

Fix any of these nonhole 00 classes and let $B$ be its singleton-class row on the 00 subcube of $H$. Every coordinate of $B$ occurs in four 00 rows; $B$ contains neither tag nor the hole. No coordinate of $B$ can be absent from an entire private layer (use union with $B$), or present on both entire private layers (cap 20). So some coordinate varies on one side, say $R$. Let $Q$ be the set of coordinates of $B$ varying on that side, with $1\le q=|Q|\le9$ since $H$ has at most 12 coordinates after normalization, including two tags and the hole. Every $Q$ coordinate occurs at most $20-12-2-4=2$ times on $R$. Joining all $R$ rows with $B$ has $m\in\{1,2\}$ different images in $R$, all containing $Q$. Within each image fibre at most one row omits all of $Q$ (the rows agree off $Q$). Every other nonimage row uses at least one of the remaining $q(2-m)$ incidences on $Q$. Therefore $|R|\le 2m+q(2-m)\le11$, contradiction.

## 6. The surviving case and the degree-32 restriction

Only $(13,17,15)$ remains. Hence the chosen partner has degree 32. Every degree-32 avoider has cap exactly 17 by the initial lower bound and maximization; the entire argument therefore applies with any degree-32 anchor and any full maximal partner attaining its avoiding maximum.

If a degree-32 point $v$ occurred eight times or more in $G$, then $n=33$. The only such row of the table is $(n,C,g,r,s,e)=(33,17,8,8,13,4)$. The regular cap on $R$ is zero, so $R$ distinguishes its eight rows using all masks of three holes. Crossing with its zero-hole row forces every hole trace on $S$ to be in the four-mask $D$. By [P, Proposition 6.2(a)], $H$ has rank at most seven (cap 17, size 33, contains zero). After the two tags and three holes, at most two regular coordinates are available for $S$. The 13 rows need both and all four regular masks, each with at most four variants of the hole trace. Writing their weights as $w_0,w_1,w_2,w_3$, the cap five on the two regular varying coordinates gives $w_1+w_3,w_2+w_3\le5$. Since $13\le 4+10-w_3$, $w_3=1$ and the other three weights are four. Both singleton fibres thus realize all four traces of $D$; joining rows with equal trace forces all four traces in the top fibre, contradiction. This completes the proof. The [remaining local counts](data/stage7/tuples-final.txt) comprise 36 coarse tuples (1, 3, 32 at $e=2,3,4$). None is asserted liftable. In particular $8\le\Delta(G)\le11$ by the final bounds on $g$.

## References and status

- **[C]** Tomás Correia, *Frankl’s union-closed sets conjecture for families of at most 64 sets (computer-assisted)*, 5 December 2026, [doi:10.5281/zenodo.24869125](https://doi.org/10.5281/zenodo.24869125). This is the prior **project** contribution used here, not external prior art or an earlier version of this structural note.
- **[P]** Yancheng Jason Peng, *Frankl’s union-closed sets conjecture for families of at most 62 sets*, 20 November 2026, [doi:10.5281/zenodo.24386036](https://doi.org/10.5281/zenodo.24386036), Lemmas 2.1–2.5, Proposition 6.2(a); §9 leaves 63 unfinished.
- **[R]** Jean-Claude Renaud, *Is the union-closed sets conjecture the best possible?*, J. Austral. Math. Soc. Ser. A 51 (1991), 276–283, [doi:10.1017/S1446788700034236](https://doi.org/10.1017/S1446788700034236), §4, p. 282.
- **[VZ]** Bojan Vučković and Miodrag Živković, *The 12-element case of Frankl’s conjecture*, IPSI Transactions on Internet Research 13(1) (2017), 65–71, [Theorem 2](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf).

AI assisted research, reductions, implementation, replays and exposition (OpenAI Responses API, gpt-6.2-sol high, task-specified provenance). No API spend telemetry. Not human-reviewed or end-to-end formalized. Exact replay applies to the noted finite components, not to the entire mathematical reduction or the imported literature. Nothing published in this stage.
