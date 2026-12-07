# One-half orientation-average bounds and exact slice–torus values for families of odd pretzel knots, with computer-assisted comparison obstructions

For odd pretzel knots, we give cobordisms that extend known bounds and exact values for real-valued slice–torus invariants. A genus-one cobordism to the oriented mirror bounds the signed orientation-average when removing one twist leaves cyclic sign symmetry. In five strands the same bound holds when the sign sum agrees with the sign of the least unmatched parameter. Relocating positive twists gives a general squeezing criterion and exact values on its domain. Cutting the pretzel surface into consecutive blocks gives a genus-controlled comparison with a connected sum and proves squeezing and the exact value one on families of seven-strand knots with separated opposite twists. A determinant square-class test excludes the locally knotted two-strand torus-link model for a residue class and bounds the number of parameter values that pass for fixed side parameters. Further computer-assisted tests obstruct particular comparison movies. The individual value on the separated five-strand benchmark for every real-valued invariant and the general conjecture of Belousov and Stepaniuk remain open.

## Introduction

On 16 October 2026, Yury Belousov and Vadim Stepaniuk gave a formula for the Rasmussen invariant of every odd pretzel knot and asked whether it determines every real-valued slice–torus invariant on these knots. For an odd-length word $w=(a_1,\ldots,a_n)$ of odd nonzero twists, cancel opposite entries as a multiset and let $\epsilon$ be the sign of the least remaining absolute magnitude. It is well defined because the word has odd length and multiset cancellation removes opposite entries in pairs. Conjecture 1 asserts $2\nu(P(w))=\epsilon-\sum_i\operatorname{sign}(a_i)$. Their Theorem 2 proves the formula for mutation-invariant slice–torus invariants, and for all such invariants when the original minimum twists have a common sign. Their Lemma 4 bounds twice the invariant between $-\sum_i\operatorname{sign}(a_i)-1$ and $-\sum_i\operatorname{sign}(a_i)+1$ without these restrictions. Their §3.2 singles out the separated example $P(7,3,5,-3,-5)$. [Belousov and Stepaniuk, Definition 1, Theorem 2, Conjecture 1, equation (2), Lemma 4 and §3.2](https://arxiv.org/html/2610.24083v1) [@BelousovStepaniuk]

The local ribbon move is due to the published pretzel constructions of Lecuona and of Belousov and Stepaniuk. Di Prisa gives the saddle from the four-strand link to the separated benchmark. Feller, Lewark and Lobb give a squeezing criterion using strongly quasipositive and strongly quasinegative endpoints, and Rudolph gives the pair-sum criterion for the pretzel surfaces used here. Herald, Kirk and Livingston show the separated benchmark is nonslice, Bryant proves a nonsliceness theorem for the one-pair five-strand family, and Belousov supplies the determinant formula. The contributions carried forward here are the general oriented mirror movie and its bounds, the relocation and squeezing criterion, and the five-strand extension using sign-preserving twist comparisons. [@Lecuona; @DiPrisa; @Squeezed; @Rudolph; @HeraldKirkLivingston; @Bryant; @BelousovAlexander; @Values; @CorreiaMirror]


For the connected-sum comparison, the three-strand squeezing results of Feller, Lewark and Lobb and the pair-sum criterion of Rudolph supply the comparison knots. The disk cuts and odd-band completions below let their invariant values determine those of the original seven-strand presentations. The proof tracks the two boundary orientations. [@Squeezed; @Rudolph]


The later comparisons use the link Rasmussen invariant, branched-cover linking forms, surface cuts and Khovanov computations. Those obstructions delimit concrete ways to reach a comparator whose value is known on the benchmark. The algebraic and computational inputs to each obstruction are specified below.

## Carried forward

The first mirror edition appeared on 6 December 2026. Its theorem, proof and replay are reproduced here along with the subsequent squeezing, five-strand and connected-sum comparisons and the supporting obstructions. [First edition](https://doi.org/10.5281/zenodo.24899991)

| Edition | Theorem | Location |
| --- | --- | --- |
| First edition | Oriented genus-one mirror cobordism, signed average at most one half, and integer consequences | [Theorem 1 and proof](#mirror), [examples](#mirror-examples), [replay](#replay-mirror) |
| Consolidated edition | Squeezing criterion and the individual real-valued formula, with its sign dual | [Theorem 2 and proof](#squeezing), [replay](#replay-squeezing) |
| Consolidated edition | Five-strand comparators, two separated subfamilies and nonsliceness of the one-pair subfamily | [Example proofs](#squeezing-examples), [replay](#replay-squeezing) |
| Consolidated edition | Directed comparator obstruction and its restricted cyclic-word model | [Proposition 5 and proof](#obstruction), [replay](#replay-obstruction) |
| Consolidated edition | Five-strand signed orientation-average bound and integer consequence | [Theorem 3 and proof](#five-strand), [replay](#replay-five) |
| Consolidated edition | Distinct nonslice one-pair family outside the deletion criterion | [Example proof](#one-pair), [replay](#replay-five) |
| Consolidated edition | Monotone paired-core reduction and the three five-strand tail-two patterns | [Proposition 4 and proof](#reduction), [replay](#replay-five) |
| Consolidated edition | Oriented connected-sum cobordism and the deficit inequality | [Theorem 6](#partition), [proof](#proof-partition), [replay](#replay-block) |
| Consolidated edition | Seven-strand squeezing and exact value one on both orientations, including two distinct diagonal families | [Corollary 7](#seven-strand), [proof](#proof-seven-strand), [replay](#replay-block) |
| Consolidated edition | Restricted cyclic-word model satisfies the partition inequalities and their sign duals | [Proposition 8 and proof](#partition-obstruction), [replay](#replay-block) |
| Consolidated edition | No positive-Rasmussen fusion after a whole-band or disk-cut first saddle on the interleaved family | [Proposition 9 and proof](#standard-saddle-obstruction), [replay](#replay-saddles) |
| Consolidated edition | Marked untwisted cut, oriented half-turn, its two components and their determinant formulas | [Proposition 10 and proof](#marked-cut), [replay](#replay-saddles) |
| Consolidated edition | Untwisted and negatively framed face-band classification, including positive one-half-twist bands | [Proposition 11 and proof](#face-band), [replay](#replay-saddles) |
| Consolidated edition | Marked-cut strong concordance obstruction, with modulo-eight exclusion, density bound and exclusions on eleven of the 23 specified marks | [Proposition 12 and proof](#strong-concordance), [replay](#replay-saddles) |
| Consolidated edition | Norm polynomial and off-root signature and nullity for the standard Hopf candidates | [Proposition 16 and proof](#hopf-norm), [replay](#replay-hopf) |
| Consolidated edition | Colored signature obstructions for the ten determinant-242 and determinant-578 marks | [Proposition 17 and proof](#colored-signature), [replay](#replay-hopf) |
| Consolidated edition | Signed trefoil-fusion obstruction for 102 of 103 specified marks and a determinant-divisibility condition | [Proposition 13 and proof](#trefoil-screen), [replay](#replay-surgery) |
| Consolidated edition | Cyclic primary obstruction and genus-two surface result for determinant 450 | [Proposition 14 and proof](#taut-surfaces), [replay](#replay-surgery) |
| Consolidated edition | Single-passage surface cuts exclude the specified positive comparator | [Proposition 18 and proof](#single-passage), [replay](#replay-arcs) |
| Consolidated edition | Two-passage surface cuts exclude genus-one alternating positive universal comparators | [Proposition 19 and proof](#two-passage), [replay](#replay-arcs) |
| Consolidated edition | Visible Conway cuts and specified core framings exclude a positive trefoil fusion | [Proposition 20 and proof](#conway-cuts), [replay](#replay-conway) |
| Consolidated edition | Two-passage cuts of the displayed determinant-758 surface exclude a positive trefoil fusion | [Proposition 21 and proof](#displayed-758), [replay](#replay-conway) |
| Consolidated edition | The marked determinant-758 link is non-quasi-alternating | [Proposition 15 and proof](#jones-obstruction), [replay](#replay-khovanov) |
| Consolidated edition | Graded fusion conditions for both relative orientations and compatibility of the trefoil with the tests in the original orientation | [Proposition 22 and proof](#dot-test), [replay](#replay-khovanov) |

## Theorem 1. Genus-one cobordism to the oriented mirror {#mirror}

For an oriented knot $K$, write $K^{\mathrm{rev}}$ for reversal of its orientation and $mK$ for the mirror with its transported orientation. Then $-K=m(K^{\mathrm{rev}})$ is the inverse in the smooth oriented concordance group. We use the sign convention in Belousov–Stepaniuk. A real-valued slice–torus invariant $\nu$ is additive, satisfies $|\nu(K)|\le g_4(K)$, and takes the value $g_4(T)$ on every positive torus knot $T$. [Belousov–Stepaniuk, Definition 1](https://arxiv.org/html/2610.24083v1#S1)

Let $r$ be odd and $B=(b_1,\ldots,b_{2k})$ a nonempty even-length word of odd integers. Assume $-B=(-b_1,\ldots,-b_{2k})$ is a cyclic rotation of $B$. Put $K=P(r,B)$ and $\epsilon=\operatorname{sign}(r)$. There is a connected, oriented genus-one cobordism from $K$ to $mK$. In particular, $g_4(K\mathbin{\#}K^{\mathrm{rev}})\le1$. Every real-valued slice–torus invariant satisfies

$$
0\le -\epsilon\,\frac{\nu(K)+\nu(K^{\mathrm{rev}})}{2}\le \frac12.
$$

If $\nu(K)=\nu(K^{\mathrm{rev}})$, the same bound holds for $-\epsilon\nu(K)$. If in addition either value is an integer, both are zero. Without reversal invariance, if both values are integers then at least one is zero.

### Proof

Draw the usual pretzel surface with two disks connected by bands, in cyclic order. Each band has the signed number of half twists specified by its parameter. Since every band has odd half-twist parity, a choice of compatible orientations on the disks extends across every band. On the boundary diagram, the top-left end of each twist box points into the box and the top-right end points out. Each box sends its top-left end to its bottom-right end, and the bottom arc then goes into the bottom-left end of the next box. The next top-left end met lies two boxes later, modulo the number of boxes. This gives one boundary component for odd length and two for even length. It also tracks the orientations on the link obtained by deleting a band. The two-disk surface convention is the canonical pretzel surface. [Feller–Lewark–Lobb, *Squeezed knots*, Example 2.13](https://maths.dur.ac.uk/users/andrew.lobb/sqz.pdf#page=9)

Let $j$ be such that $-B=(b_{j+1},\ldots,b_{2k},b_1,\ldots,b_j)$. First use the inverse of attaching the band with $r$ half twists, a saddle that splits $K$ into the coherently oriented two-component link $P(B)$. Within the gap after $b_j$, attach a new band with $-r$ half twists between the same pair of disks. For $j=0$ take the gap before $b_1$. This band has the same parity as the band removed, so it extends the very same disk orientations along the intermediate link. The new saddle merges the two components. Its boundary is

$$
P(b_1,\ldots,b_j,-r,b_{j+1},\ldots,b_{2k})
\cong P(-r,-B)=mK.
$$

The rotation in this equality preserves the indicated orientations, as it carries top-left to top-left and bottom-left to bottom-left. Reflecting across the projection plane changes every twist sign while keeping the direction of every strand. Both saddles are supported in the corresponding band neighbourhoods, at distinct movie levels. Their traces are orientable and connected. The total Euler characteristic is $-2$, with two boundary circles, so the genus is one. The standard cobordism distance identity gives $g_4(K\#(-mK))\le1$, and $-mK=K^{\mathrm{rev}}$. [Feller–Lewark–Lobb, *On the values taken by slice torus invariants*, §2, proof of Proposition 10](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/on-the-values-taken-by-slice-torus-invariants/73CE379156C812770C264B0814BB07F5)

The signs in $B$ sum to zero since it is a cyclic permutation of $-B$. Thus the sign sum for $K$ is $\epsilon$, and the same is true for $K^{\mathrm{rev}}$, whose tuple is the reverse of the original tuple. Lemma 4 of Belousov–Stepaniuk therefore gives $0\le -\epsilon\nu(J)\le 1$ for $J=K,K^{\mathrm{rev}}$. Additivity and the slice-genus bound give $|\nu(K)+\nu(K^{\mathrm{rev}})|\le 1$ by the displayed cobordism. Combining the inequalities proves the assertion and the integer corollaries. [Herald–Kirk–Livingston, §11, before Theorem 11.1](https://arxiv.org/pdf/0804.1355#page=20), [Belousov–Stepaniuk, Lemma 4](https://arxiv.org/html/2610.24083v1#S2)

### Examples {#mirror-examples}

For $B=(a_1,\ldots,a_k,-a_1,\ldots,-a_k)$ the rotation is by $k$. For the preprint's example the movie is

$$
P(7,3,5,-3,-5)\longrightarrow P(3,5,-3,-5)
\longrightarrow P(3,5,-7,-3,-5)\cong P(-7,-3,-5,3,5).
$$

The two knots in the movie have opposite twist signs in the same cyclic order. The concordance inverse of the first knot has the reversed order with negated signs. For $K=P(r,a,b,-a,-b)$ with positive odd $3\le a<b<r$, the opposite minimum twists are separated. Neither opposite pair can be cancelled by an adjacent-band move on this diagram, and both minimum signs occur, outside the hypothesis of Theorem 2(b). The conjectured value is zero because the surviving parameter after multiset cancellation is $r$. For fixed $a=3$, odd $b\ge5$, and $r=b+2$, the determinants $9b^2$ are distinct. [Belousov–Stepaniuk, Theorem 2 and §3.2](https://arxiv.org/html/2610.24083v1), [Belousov, determinant formula, Corollary 1](https://arxiv.org/html/2502.10370v4#S2.SS1)

Di Prisa exhibited the first saddle of the five-strand example in reverse, joining the two components of the four-strand link. Reflecting that saddle and rotating the middle link also recovers the benchmark cobordism. The construction above locates the second band at a cyclically prescribed gap for every admissible word. [Di Prisa, §3.1 and Figure 5](https://arxiv.org/pdf/2207.04985v2#page=4)

## Theorem 2. Squeezing by relocating positive twists {#squeezing}

Let \(w=(a_1,\ldots,a_n)\) be a cyclic word of nonzero odd integers, with \(n>0\) odd. Delete a set of positive letters, then successively cancel adjacent opposite pairs in the remaining cyclic word. Suppose the resulting word is nonempty and all its letters of least absolute value are positive. Then \(P(w)\) is squeezed in the sense of Feller, Lewark and Lobb, and for every real-valued slice–torus invariant \(\nu\),
\[
  2\nu(P(w))=1-\sum_i\operatorname{sign}(a_i).
\]
Under these hypotheses the least absolute value remaining after multiset cancellation in \(w\) also has positive sign, so this is the value in Conjecture 1. Taking the concordance inverse gives the sign-dual assertion. Both knot orientations are covered. [Belousov and Stepaniuk, Definition 1, Theorem 2 and Conjecture 1](https://arxiv.org/html/2610.24083v1#Thmconjecture1) · [Feller, Lewark and Lobb, *Squeezed knots*, Definition 1.1 and Proposition 2.2](https://arxiv.org/html/2202.12289#S2)

In particular, for all positive odd \(r,a,b,c\) with \(r<c\),
\[
  \nu(P(r,a,b,-a,-c))=0.
\]
The subfamily \(a=3, r=5, c=b\ge7\), \(b\) odd, has two separated opposite pairs and includes infinitely many distinct knots. The subfamily \(a=3, r=5, c=b+2\), \(b\ge7\) odd, has only one opposite pair and consists of pairwise distinct nonslice knots. Both have opposite signs at the original minimum, outside Theorem 2(b). The proof applies to invariants without a mutation, orientation-reversal, or integrality hypothesis.

### Proof of the slice–torus formula

Write \(S(v)=\sum_i\operatorname{sign}(v_i)\) and \(Z_\nu(v)=\nu(P(v))+(1+S(v))/2\) for any odd-length word \(v\). Lemma 4 of Belousov and Stepaniuk gives \(0\le Z_\nu(v)\le1\). Their Theorem 2(b) gives \(Z_\nu(v)=1\) when the least-absolute-value letters are all positive, including the one-band unknot. [Belousov and Stepaniuk, Lemma 4 and proof of Theorem 2(b)](https://arxiv.org/html/2610.24083v1#S2)

Use the canonical surface with two disks connected by the cyclically ordered twisted bands. Choose the compatible disk orientations, which extend over every odd-twist band. Whenever a designated positive band is to be deleted, undo its attachment by one oriented saddle. The remaining even-length word has a two-component boundary. In the rectangular drawing, an odd band switches the upper and lower rows of the two boundary arcs while the connecting arcs preserve the row. This gives two circuits at even length and one at odd length. Now attach a band with \(-M\) half twists, for a positive odd \(M\), in any chosen gap between the remaining bands. A small sector between the old bands supports this attachment. Its odd parity extends the same two disk orientations, and its saddle merges the two components. Removing and replacing the band thus gives a connected genus-one cobordism, with two saddles and two boundary knots. Reversing the disk orientations reverses the orientations of all boundaries in the movie. [Feller, Lewark and Lobb, *Squeezed knots*, Example 2.13](https://arxiv.org/html/2202.12289#S2) · [Correia, 6 December 2026, two-disk saddle construction and orientation check](https://doi.org/10.5281/zenodo.24899991)

At each replacement \(v\to v'\), we have \(S(v')=S(v)-2\), and \(\nu(P(v'))-\nu(P(v))\le1\) by the genus bound and additivity. Consequently \(Z_\nu(v')\le Z_\nu(v)\). Replacing a band gives this one-sided inequality even when its new gap is far from the old gap. [Feller, Lewark and Lobb, *On the values taken by slice torus invariants*, §2, proof of Proposition 10, cobordism-distance identity](https://arxiv.org/html/2202.13818#S2)

Fix a surviving least-absolute-value letter of the short word in the hypothesis, of value \(m>0\). Put all replacement bands of magnitude \(M>m\) immediately after this survivor. None of the prescribed adjacent cancellations uses that gap because the survivor is never cancelled. Each prescribed cancellation is now an adjacent ribbon cancellation in the enlarged word. It gives a concordance and leaves the sign sum unchanged, so it leaves \(Z_\nu\) unchanged. At the endpoint the original survivors have minimum \(m\), all positive at magnitude \(m\), and the inserted negative letters have larger magnitude. Thus the endpoint has \(Z_\nu=1\). The inequalities along the movie and the initial upper bound force \(Z_\nu(w)=1\). This includes deletion of the empty set, or reaching a one-letter word. [Belousov and Stepaniuk, §2, proof of Theorem 2(a) and Figure 7](https://arxiv.org/html/2610.24083v1#S2) · [Ana G. Lecuona, *On the slice-ribbon conjecture for pretzel knots*, Figure 1](https://msp.org/agt/2015/15-4/agt-v15-n4-p07-p.pdf#page=7)

To check the right-hand side of Conjecture 1, let \(v_0\) be the short word after the prescribed cancellations and before putting the replacements back. The tallies \(C_t(v_0)=\sum_{|(v_0)_i|\le t}\operatorname{sign}((v_0)_i)\) vanish for \(t<m\), and \(C_m(v_0)>0\). The original multiset is recovered from \(v_0\) by restoring positive deleted letters and opposite pairs. Every tally through \(m-1\) is therefore nonnegative in \(w\), and \(C_m(w)>0\). Its first nonzero tally is positive. Its threshold is precisely the least absolute value remaining after multiset cancellation.

### The squeezing cobordism

At the endpoint of the preceding construction keep the positive minimum \(m\) and replace every other positive letter by a negative letter of absolute value greater than \(m\). The resulting word for \(J^+\) has only one positive letter and all negative magnitudes exceed it. Its canonical surface is quasipositive by Rudolph's Theorem 4.5, since every pair sum is strictly negative. The one-band surface is a disk. Every replacement in the full path from \(K=P(w)\) to \(J^+\) lowers the sign sum by two and contributes one genus. The adjacent cancellations contribute zero genus and preserve the sign sum. Both endpoints have \(Z_\nu=1\), so the total genus equals \(\nu(J^+)-\nu(K)\). [Lee Rudolph, *Quasipositive pretzels*, Theorem 4.5](https://arxiv.org/html/math/9908028)

For the other side, let \(p\) and \(q\) count the positive and negative letters of \(w\). If \(q\) is even, remove the negative bands in pairs, using two oriented saddles per pair. If \(q\) is odd, replace one negative band by a positive band first, then remove the remaining negative bands in pairs. In either case the same disk orientations give one, two, then one boundary component in each pair of saddles. This produces a genus-\(\lceil q/2\rceil\) cobordism from \(K\) to an all-positive-parameter pretzel \(J^-\) with \(p+(q\bmod 2)\) bands. Its mirror satisfies Rudolph's negative-pair-sum condition, so \(J^-\) is strongly quasinegative. Theorem 2(b) gives \(\nu(J^-)=(1-p-(q\bmod 2))/2\), and the proved value \(\nu(K)=(1-p+q)/2\) gives \(\nu(K)-\nu(J^-)=\lceil q/2\rceil\). [Lee Rudolph, *Quasipositive pretzels*, Theorem 4.5](https://arxiv.org/html/math/9908028) · [Belousov and Stepaniuk, Theorem 2(b)](https://arxiv.org/html/2610.24083v1#Thmtheorem2)

Gluing along \(K\) gives a connected cobordism from \(J^+\) to \(J^-\) with genus \(\nu(J^+)-\nu(J^-)\). Every connected oriented cobordism between those endpoints has at least that genus by the slice–torus genus inequality. Proposition 2.2 of Feller, Lewark and Lobb gives squeezedness. Mirroring and reversing the orientations in the movie exchanges the two quasipositivity signs and preserves genus minimality, proving the sign-dual case. [Feller, Lewark and Lobb, *Squeezed knots*, Proposition 2.2](https://arxiv.org/html/2202.12289#S2)

### Five-strand examples {#squeezing-examples}

For \((r,a,b,-a,-c)\), replace \(b\) by \(-M\) after \(-c\) with \(M>r\). The two saddles have intermediate word \((r,a,-a,-c)\). Cancel the now-adjacent \(a,-a\), reaching \(P(r,-c,-M)\), which has \(\nu=1\) by Theorem 2(b). Lemma 4 gives \(\nu\le0\) at the start, and the genus-one comparison gives \(\nu\ge1-1=0\). The negative endpoint of the squeeze is \(P(r,a,b)\). This direct movie applies even when all original twist magnitudes exceed one and the opposite twists are separated. [Belousov and Stepaniuk, Theorem 2(b) and Lemma 4](https://arxiv.org/html/2610.24083v1#S2)

For the stated subfamilies the odd-pretzel determinant formula gives \(a^2|bc+r(c-b)|\), obtained by multiplying the product of the five twists by the sum of their reciprocals and taking absolute values. This is \(9b^2\) if \(c=b\), or \(9(b(b+2)+10)\) if \(c=b+2\). Both increase strictly in \(b\ge7\). The second case has exactly one canceling pair and no unit twists, so Bryant's Theorem 2.4 rules out sliceness. [Yury Belousov, *Explicit Formulas for the Alexander Polynomial of Pretzel Knots*, Corollary 1](https://arxiv.org/html/2502.10370v4#S2.SS1) · [Kathryn A. Bryant, *Slice implies mutant ribbon for odd 5-stranded pretzel knots*, Theorem 2.4](https://msp.org/agt/2017/17-6/agt-v17-n6-p11-p.pdf#page=7)

## Theorem 3. Five-strand orientation-average bound {#five-strand}

Let $K=P(a_1,\ldots,a_5)$ be an oriented pretzel knot with all $a_i$ odd. Put $S=\sum_i\operatorname{sign}(a_i)$. Cancel opposite parameters as a multiset and let $\epsilon$ be the sign of the least absolute value left. If $S=\epsilon$, then every real-valued slice–torus invariant satisfies

$$
0\le -\epsilon\,\frac{\nu(K)+\nu(K^{\mathrm{rev}})}{2}\le \frac{1}{2}.
$$

Here $K^{\mathrm{rev}}$ is the knot with reversed orientation. In particular $\nu(K)=0$ for every integer-valued slice–torus invariant unchanged by orientation reversal. For these invariants this is exactly Conjecture 1 on the stated domain. The full conjecture quantifies over real-valued invariants and all odd pretzel knots. [Yury Belousov and Vadim Stepaniuk, Definition 1, Theorem 2 and Conjecture 1, equation (2)](https://arxiv.org/html/2610.24083v1#Thmconjecture1)

### Proof

It suffices to prove the assertion for $S=\epsilon=1$. Passing to the concordance inverse of a knot negates its invariant value, negates every twist and reverses the order of the twists. It takes the case $S=\epsilon=-1$ to $S=\epsilon=1$, and commutes with orientation reversal. In the positive case there are three positive and two negative entries. Lemma 4 gives $-1\le\nu\le0$ on each orientation. If there are no opposite pairs, all the unsigned minima have positive sign, so Theorem 2(b) gives zero for both orientations. [Belousov and Stepaniuk, Lemmas 2 and 4 and proof of Theorem 2](https://arxiv.org/html/2610.24083v1#S2) · [Chris Herald, Paul Kirk and Charles Livingston, §11, before Theorem 11.1](https://arxiv.org/pdf/0804.1355#page=20)

First consider a five-strand word with two opposite pairs and one positive surplus $r$. If any opposite pair is adjacent in the cyclic word, cancel it by the oriented ribbon move. The resulting three-strand word has another opposite pair and is slice. Each concordance therefore gives value zero. If there is no adjacent pair, cut the cyclic word just after the selected surplus $r$. In the resulting linearly ordered four positions, the pairing of the first with the second or fourth would force an adjacent opposite pair, at positions $(1,2)$ or $(2,3)$ respectively. So the word is $J=P(r,x,y,-x,-y)$ with $r>0$. This argument uses a pairing of occurrences and allows repeated parameters. [Belousov and Stepaniuk, §2, proof of Theorem 2(a), Figure 7](https://arxiv.org/html/2610.24083v1#S2)

For clarity, the mirror movie on $J$ uses the canonical two-disk surface. Remove the $r$-band by an oriented saddle, giving the coherently oriented two-component boundary of the four remaining odd bands. Attach a band with $-r$ half twists in the gap after $y$. A narrow free sector between successive bands supports this attachment. Odd parity extends the same two disk orientations and the band merges the two components. One can count the components by tracing the two boundary rows. Each odd band exchanges the rows, so an odd number of bands gives one circuit and an even number gives two. The endpoint word is $(x,y,-r,-x,-y)$, a cyclic rotation of the oriented mirror word $(-r,-x,-y,x,y)$. Both saddles together have Euler characteristic $-2$ and two boundary circles, giving an oriented, connected genus-one cobordism. Thus $g_4(J\mathbin{\#}J^{\mathrm{rev}})\le1$, using the cobordism distance identity and the fact that the inverse of the oriented mirror is $J^{\mathrm{rev}}$. Additivity, the genus bound and the nonpositive signs from Lemma 4 give $-\nu(J)-\nu(J^{\mathrm{rev}})\le1$. [Tomás Correia, 6 December 2026, mirror cobordism, theorem and proof](https://doi.org/10.5281/zenodo.24899991) · [Peter Feller, Lukas Lewark and Andrew Lobb, *On the values taken by slice torus invariants*, §2, proof of Proposition 10](https://arxiv.org/html/2202.13818#S2)

If $K$ has exactly one opposite pair, denote its entries by $a,-a$ with $a>0$. The three unmatched entries are $u,v,-c$ with $u,v,c>0$ and, after naming the smaller positive entry $u$, $u<c$. In the slot occupied by $-c$, shorten the negative twist to $-u$ and call the resulting knot $J$. This increases the parameter by $c-u>0$, an even number. Both strands in the twist box are oriented oppositely. The antiparallel full-twist inequality gives $\nu(J)\le\nu(K)$ and reversing the orientations of both knots preserves the antiparallel condition, so $\nu(J^{\mathrm{rev}})\le\nu(K^{\mathrm{rev}})$. The new word has the pairs $(a,-a)$ and $(u,-u)$ and positive surplus $v$, in the inherited cyclic order. Its orientation-average is at least $-1/2$ by the preceding case. This gives the asserted bound on $K$. For a reversal-invariant integer-valued $\nu$, the interval for the individual value is $[-1/2,0]$ in the positive case, which contains only zero. [Belousov and Stepaniuk, Lemma 2 and proof of Theorem 2(b)](https://arxiv.org/html/2610.24083v1#S2)

### An infinite one-pair family {#one-pair}

For odd $b\ge5$, take $K_b=P(b+4,3,b,-3,-(b+2))$. It has a separated opposite minimum pair $3,-3$ and its unmatched parameters are $b+4,b,-(b+2)$. The comparison shortens $-(b+2)$ to $-b$ so the second opposite pair forms without permuting the boxes. The determinant formula gives

$$
\det(K_b)=9\bigl(b(b+2)+2(b+4)\bigr)=9\bigl((b+2)^2+4\bigr).
$$

These integers increase strictly and are nonsquares, since $(b+2)^2 < (b+2)^2+4 < (b+3)^2$ at $b\ge5$. The knots are pairwise distinct and nonslice. Nonsliceness also follows from Bryant's theorem for one opposite pair and no unit twists. The earlier criterion by deleting positive twists cannot certify this family. To cancel $3,-3$ it would have to delete $b$, since the other gap contains the undeletable negative twist $-(b+2)$. The remaining negative minimum is smaller than $b+4$. Keeping the opposite pair leaves both signs at the minimum, and deleting the positive $3$ leaves the negative minimum. [Belousov, *Explicit Formulas for the Alexander Polynomial of Pretzel Knots*, Corollary 1](https://arxiv.org/html/2502.10370v4#S2.SS1) · [Kathryn A. Bryant, Theorem 2.4](https://msp.org/agt/2017/17-6/agt-v17-n6-p11-p.pdf#page=7) · [Earlier written squeezing criterion, 6 December 2026](#squeezing)

## Proposition 4. Reduction for subsequent comparisons {#reduction}

For any odd-length word, after taking the concordance inverse if necessary, let $m>0$ be the least unmatched magnitude and assume the unmatched sign there is positive. Write

$$
Z_\nu(w)=\nu(P(w))+\frac{1+\sum_{a\in w}\operatorname{sign}(a)}2 .
$$

Then $Z_\nu\in[0,1]$, and the conjecture predicts $Z_\nu(w)=1$. At each magnitude below $m$ the positive and negative counts balance. Keep all those entries and all occurrences of $-m$. Keep exactly one more $+m$ than the number of occurrences of $-m$. Replace all the other positive entries at least $m$ by $-(m+2)$, and shorten each negative entry below $-(m+2)$ to $-(m+2)$.

A sign-changing replacement is an oriented genus-one move: remove the chosen odd band by a saddle and reattach an odd band of the new parameter to the same gap by a second saddle, with the disk orientations as in the mirror construction above. The invariant increases by at most one while the sign sum drops by two. A shortening has fixed sign and is nonincreasing by Lemma 2. Hence $Z_\nu$ is nonincreasing throughout. The final word still has positive first imbalance, consists of paired entries of magnitudes at most $m$, one surplus $+m$, and an even number of copies of $-(m+2)$. The even count follows from the original odd length. Proving $Z_\nu=1$ for all these words proves it on the full original domain, and any violation propagates to a word of this form. This reduction applies to the same real-valued quantifier. [Belousov and Stepaniuk, Lemmas 2 and 4 and Conjecture 1](https://arxiv.org/html/2610.24083v1#S2)

In length five, the tail has size four, two or zero. Size four has a positive common minimum. Adjacent opposite pairs reduce to length three and preserve the conjectured value by concordance and the sign-sum formula. If the tail has size two and no opposite pair is adjacent, put $-a$ first, with $a\le m$ the magnitude of the single pair, and let $M=m+2$. Up to reversing the cyclic order, $+a$ is in the third position. The possible patterns are

$$
(-a,m,a,-M,-M),\qquad (-a,-M,a,m,-M),\qquad (-a,-M,a,-M,m).
$$

Only the middle pattern avoids adjacency when $a=m$. A unit opposite pair can be brought together by flypes. Size zero has two opposite pairs and the positive surplus, hence either cancels or is the separated pattern $(m,x,y,-x,-y)$ above. All permutations used in this classification are rotations or order reversals. In applying it to invariants with no reversal hypothesis, each listed pattern represents both its indicated orientation and its reverse. For integer-valued reversal-invariant invariants the size-zero case is already settled, so a five-strand counterexample for this class requires one of the three size-two patterns, with $a\ge3$. [Feller, Lewark and Lobb, *Squeezed knots*, Example 2.13](https://arxiv.org/html/2202.12289#S2) · [Bryant, paragraph following Theorem 2.4 and Figure 3](https://msp.org/agt/2017/17-6/agt-v17-n6-p11-p.pdf#page=7)

## Proposition 5. Directed pretzel comparator obstruction {#obstruction}

Let \(w=(a_1,\ldots,a_n)\) be a cyclic word of nonzero odd integers, with \(n>0\) odd. For a real-valued slice–torus invariant let
\[
Z_\nu(w)=\nu(P(w))+\frac{1+\sum_i\operatorname{sign}(a_i)}2.
\]
We have \(0\le Z_\nu(w)\le1\). When the parameters of smallest absolute value all have the same sign, \(Z_\nu=1\) for positive minima and \(Z_\nu=0\) for negative minima. The one-band words represent the unknot and obey the same rule. Call these two types of words the upper and lower anchors. [Belousov and Stepaniuk, Definition 1, Theorem 2(b) and Lemma 4](https://arxiv.org/html/2610.24083v1)

The directed moves below encode \(Z_\nu(v)\le Z_\nu(w)\) on an edge from \(w\) to \(v\).

1. Increase one parameter by a positive even amount, keeping its sign.
2. Replace any positive parameter by any negative parameter, possibly at a different gap.
3. Delete two positive parameters, or insert two negative parameters, at arbitrary positions.
4. Insert or delete adjacent opposite parameters, cyclically rotate, or flype a unit parameter past a neighbor.

The first move uses the antiparallel full-twist inequality. The next two use genus-one cobordisms formed by two oriented saddles removing or inserting bands on the two-disk pretzel surface. The sign sum drops by two, absorbing the genus-one cost in the normalized inequality. The fourth move uses ribbon cancellation, orientation-preserving rotation and the unit flype. [Belousov and Stepaniuk, Lemma 2 and §2, Figure 7](https://arxiv.org/html/2610.24083v1#S2) · [Bryant, proof of Theorem 2.4, discussion preceding Figure 3](https://msp.org/agt/2017/17-6/agt-v17-n6-p11-p.pdf#page=7) · [Correia, 6 December 2026, two-disk saddle construction](https://doi.org/10.5281/zenodo.24899991)

### Obstruction

For positive odd \(t\), define the tally
\[
C_t(w)=\sum_{|a_i|\le t}\operatorname{sign}(a_i).
\]
Let \(F_t\) be the free group with one generator \(x_j\) for each odd \(3\le j\le t\). Delete the unit letters and the letters of magnitude greater than \(t\), and read the remaining word as a conjugacy class \(W_t(w)\) in \(F_t\), using \(x_{|a_i|}^{\operatorname{sign}(a_i)}\) for each retained letter. Conjugacy makes the test independent of the start of the cyclic word.

**Lemma.** On each move, every tally \(C_t\) is nonincreasing. If all the tallies through \(t\) are unchanged, then \(W_t\) is unchanged.

**Proof.** Raising a positive parameter moves its positive contribution to later thresholds. Raising a negative parameter moves its negative contribution to earlier thresholds. In either case, preserving all the tallies through \(t\) forces both the old and new magnitudes to exceed \(t\). The sign-changing replacement and the two-band moves only remove positive terms or add negative terms. Preserving \(C_t\) for these moves forces every affected magnitude to exceed \(t\). Opposite-pair cancellation and its inverse preserve each tally and act on the projected word by free cancellation or insertion, including across its cyclic cut. A unit flype preserves each tally and has no effect after units are discarded. Rotation conjugates the product in \(F_t\). ∎

**Proposition.** Suppose \(C_j(w)=0\) for every positive odd \(j\le t\), while \(W_t(w)\) is nontrivial. There is no directed path from \(w\) to any upper anchor or from any lower anchor to \(w\), at any word length or parameter size.

**Proof.** If the least magnitude \(m\) at a putative upper endpoint is at most \(t\), its tally \(C_m\) is strictly positive, contradicting monotonicity. Otherwise all tallies through \(t\) are zero at both endpoints. Monotonicity then keeps each of them zero along the entire path, so the lemma preserves \(W_t\), which is trivial at the endpoint. The concordance inverse \(w^*=(-a_n,\ldots,-a_1)\) negates each tally and inverts the free-group word, preserving the obstruction. The involution reverses the directed moves and exchanges the two anchor types, giving the assertion about paths from lower anchors. ∎

For \(w=(r,a,b,-a,-b)\) with odd \(3\le a<b<|r|\), at \(t=b\) the projected word is the nontrivial cyclically reduced commutator \(x_ax_bx_a^{-1}x_b^{-1}\). All tallies through \(b\) vanish. This includes \(P(7,3,5,-3,-5)\) and excludes a path to the common-sign minimum comparator \(P(1,-3,-5)\). Changing the order to \((r,a,-a,b,-b)\) makes the projected word trivial, in agreement with the two adjacent cancellations.

### A model of the restricted inequalities

For each word take the first positive odd \(t\) such that \(C_t\ne0\) or \(W_t\ne1\). This exists because the final sign sum is odd. Define \(Z_*(w)\) to be \(1\) if \(C_t>0\), \(0\) if \(C_t<0\), and \(1/2\) if \(C_t=0\).

This assignment has the anchor values, satisfies \(Z_*(w^*)=1-Z_*(w)\), and is nonincreasing on every directed edge. For the last assertion, compare the two lists of tallies through the earlier of the two first thresholds. If they agree there, the lemma preserves the projected word there and at all earlier thresholds, so the two first thresholds and outputs agree. If a tally first changes before the earlier threshold, the output on the terminal word is \(0\) because its tally becomes negative from zero. If the first change is at that threshold, the initial tally is positive or the terminal tally is negative, by monotonicity. In either case the terminal output is at most the initial one.

Reversing the word preserves the tallies and whether each projected word is trivial, so it preserves \(Z_*\). For the family \(w=(r,B)\) with \(-B\) a cyclic rotation of \(B\), the tallies below \(|r|\) all vanish, and the tally at \(|r|\) is \(\operatorname{sign}(r)\). Thus \(Z_*(w)\) is \(1/2\) if a projected word becomes nontrivial before \(|r|\), or has the anchor value for \(\operatorname{sign}(r)\) otherwise. Once \((1+\sum_i\operatorname{sign}(a_i))/2\) is subtracted, these values satisfy the preceding stage's bound on the signed orientation-average across that entire family. In particular the restricted model assigns \(-1/2\) to the benchmark and its reverse.

The model is a function on cyclic words satisfying the stated subset of inequalities and identifications. It supplies no slice–torus invariant on the concordance group. Relationships arising from other diagrams, other cobordisms or global concordance additivity can impose more conditions. This calculation gives an obstruction to a specific proof method for Conjecture 1. [Belousov and Stepaniuk, Conjecture 1 and §3.2](https://arxiv.org/html/2610.24083v1#S3.SS2)

## Disk cuts and connected sums

For an odd-length word $v$ of odd integers, let $P(v)$ be the oriented pretzel knot with the sign convention of Belousov and Stepaniuk, and let

$$
S(v)=\sum_{a\in v}\operatorname{sign}(a),\qquad
Z_\nu(v)=\nu(P(v))+\frac{1+S(v)}{2}.
$$

Here $\nu$ is any real-valued slice–torus invariant. Lemma 4 of Belousov and Stepaniuk gives $0\le Z_\nu(v)\le1$. Their Conjecture 1 predicts $2\nu(P(v))=\epsilon-S(v)$, where $\epsilon$ is the sign of the least magnitude with unequal positive and negative multiplicities in $v$. [Yury Belousov and Vadim Stepaniuk, *Explicit formula for the Rasmussen invariant of odd pretzel knots*, Definition 1, Lemma 4 and Conjecture 1, equation (2)](https://arxiv.org/html/2610.24083v1)

### Theorem 6 {#partition}

Partition the cyclic word $w$ into $k\ge1$ nonempty consecutive blocks $I_1,\ldots,I_k$. For each even-length block, insert a negative odd parameter between two successive entries inside the block. Leave each odd-length block as it is. Write $w_j$ for the resulting odd-length words and $e$ for the number of even blocks. There is a connected, smooth, oriented cobordism

$$
P(w)\longrightarrow P(w_1)\mathbin{\#}\cdots\mathbin{\#}P(w_k)
$$

of genus $(k-1+e)/2$. For both orientations of the input knot, with the corresponding summand orientations, it gives

$$
1-Z_\nu(w)\le \sum_{j=1}^k(1-Z_\nu(w_j)).
$$

In particular, $Z_\nu(w)=1$ whenever every $Z_\nu(w_j)=1$. If this holds for all real-valued slice–torus invariants, then $2\nu(P(w))=1-S(w)$ for all of them. When each completed word also has positive first imbalance, so does $w$, and the equality is the formula of Conjecture 1. Concordance inversion gives the lower-endpoint version with positive odd insertions and negative first imbalance.

### Corollary 7 {#seven-strand}

Suppose $a,r,s,b,c,d$ are positive odd, $r<\min(b,c)$, and $s<d$. Let $B=(s,-d)$ or $B=(-d,s)$. Then $P(a,r,-b,-c,-a,B)$ is squeezed and every real-valued slice–torus invariant equals $1$ on either orientation. In particular, each of the following families consists of pairwise distinct knots with separated opposite minimum twists outside the common-sign minimum hypothesis of Belousov and Stepaniuk's Theorem 2(b):

- $P(3,5,-M,-M,-3,5,-M)$ for odd $M\ge9$.
- $P(3,3,-M,-M,-3,-M,3)$ for odd $M\ge5$.

### Proof of Theorem 6 {#proof-partition}

Place the two disks at the ends of a solid cylinder, with the twisted bands in disjoint narrow neighborhoods of vertical generators through their attachment intervals. All twists are odd, so compatible orientations on the two disks extend across each ribbon. This is the canonical pretzel surface. In its usual boundary diagram, crossing a twist box from one end exits at the opposite end and opposite side. Following the untwisted connector to the next box preserves the row. The cyclic boundary traversal alternates rows as it passes successive boxes, giving a knot in odd length. [Peter Feller, Lukas Lewark and Andrew Lobb, *Squeezed knots*, Example 2.13, the canonical two-disk surface](https://arxiv.org/html/2202.12289#S2)

Choose the angular positions so that the bands of $I_1,\ldots,I_{k-1}$ occupy pairwise disjoint short arcs of the cylinder, each separated from neighboring blocks by a free gap. In the upper disk, for each such arc choose a chord whose endpoints lie in the two free gaps and whose cap contains the attachments of exactly that block. The chords and caps have disjoint interiors. The angular positions and widths of the bands can be adjusted along the cylinder without changing their cyclic order or twists. Remove a narrow strip along each chord in the upper disk. The ends of the strip lie on the two untwisted boundary arcs in the corresponding gaps. Its inverse is an oriented band attachment in the disk, so removing each strip is one oriented saddle. There are now $k$ pieces of the upper disk, all joined through their old bands to the uncut lower disk.

For every even block, attach the chosen odd-twist ribbon between its piece of the upper disk and the lower disk. Its two attachment intervals lie at the specified internal gap of that block. A narrow corridor at that gap supports the ribbon entirely on the block side of the separating chords. Parity lets the ribbon extend the same disk orientations, so it contributes one more oriented saddle. Reversing the orientation of the initial surface reverses every boundary orientation in the movie.

To identify the final knot, extend each chord vertically to a separating sphere in $S^3$. Concretely, the sphere can be made from the boundary of a bounded prism about the corresponding cap sector, rounded outside the cylinder. Its vertical face cuts the lower disk along that chord and runs through the strip removed from the upper disk. All of the old and new bands miss the sphere. The spheres can be chosen disjoint by keeping each prism in its cap sector near the cylinder and rounding it separately. The completed surface meets each sphere in one properly embedded arc of the lower disk. Cutting along those arcs exhibits the completed surface as the boundary connected sum of the $k$ two-disk surfaces with words $w_j$. The cut pieces of the lower disk are disks, and the band attachments in each piece retain their original cyclic order with the specified insertion. Each $w_j$ has odd length, so each piece has one boundary, and gluing across the lower-disk arcs gives the indicated oriented connected sum. In diagram terms, cutting the upper disk closes the top connectors within each block and leaves the lower connectors running between successive blocks. Cutting the lower disk closes the lower connectors within the same blocks.

All saddles occur at distinct levels. The trace is connected since it starts at a knot and every saddle attaches to the existing trace. The trace has Euler characteristic $-(k-1+e)$ and two boundary components. Its genus is $(k-1+e)/2$, an integer since the number of odd blocks is odd. Using additivity and the slice-genus bound across this cobordism gives

$$
\begin{aligned}
Z_\nu(w)
&\ge \sum_j\nu(P(w_j))-\frac{k-1+e}{2}+\frac{1+S(w)}2 \\
&= \sum_j Z_\nu(w_j)-(k-1),
\end{aligned}
$$

because $\sum_j S(w_j)=S(w)-e$. This proves the claimed inequality and upper-endpoint criterion. The genus inequality follows from the usual identification of cobordism distance with the slice genus of the connected sum with the concordance inverse. [Feller, Lewark and Lobb, *On the values taken by slice torus invariants*, §2, proof of Proposition 10](https://arxiv.org/html/2202.13818#S2)

For the sign assertion, assign to a word its sequence of differences between the counts of $+m$ and $-m$ in increasing positive odd magnitude $m$. A word has positive first imbalance precisely when the sequence is lexicographically positive relative to the zero sequence. The sum of finitely many such sequences has positive first imbalance. The sequence of $w$ is the sum of those of the completed blocks plus one positive unit at the magnitude of each inserted band. Its first imbalance is therefore positive. Concordance inversion reverses the word and negates its entries, and sends $Z_\nu$ to $1-Z_\nu$. Applying the theorem to this inverse proves the lower-endpoint version.

### Proof of Corollary 7 {#proof-seven-strand}

Use odd block $(a,r,-b,-c,-a)$ and even block $B$. Insert $-N$ between the entries of $B$ for any positive odd $N>s$. The first block, closed as a cyclic word, has adjacent twists $-a,a$. Cancel them by an oriented concordance. The second closed block is an odd three-strand knot with parameters $s,-N,-d$ in the inherited order. For $B=(s,-d)$ the genus-one cobordism of Theorem 6 followed by the cancellation reaches

$$
J^+=P(r,-b,-c)\mathbin{\#}P(s,-N,-d).
$$

For $B=(-d,s)$ the second summand is $P(-d,-N,s)$. In both cases each summand has positive least magnitude, and its parameter sign sum is $-1$. Theorem 2(b) gives value $1$ on each, hence $\nu(J^+)=2$. The genus-one comparison gives $\nu(P(w))\ge1$, and Lemma 4 gives $\nu(P(w))\le1$ because $S(w)=-1$. The least magnitude after multiset cancellation has positive sign. Cancel $a,-a$ first, and then $\min(r,s)<\min(b,c,d)$ ensures that a positive minimum survives. Thus this is the conjectured value for all real-valued invariants. [Belousov and Stepaniuk, Lemma 4, Theorem 2(b) and Figure 7](https://arxiv.org/html/2610.24083v1#S2) · [Ana G. Lecuona, *On the slice-ribbon conjecture for pretzel knots*, Figure 1](https://msp.org/agt/2015/15-4/agt-v15-n4-p07-p.pdf#page=7)

Both summands of $J^+$ are strongly quasipositive by Rudolph's negative-pair-sum criterion. Their connected sum is strongly quasipositive: place strongly quasipositive braids for the two summands on consecutive strand intervals sharing their last and first strands respectively, so the product closes to their connected sum and retains the positive embedded band generators. In the original surface, remove the four negative bands in pairs by undoing their attachments. The remaining five, then three, bands have odd parity of their count after each pair of saddles and thus a knot boundary. This gives a genus-two cobordism to $J^-=P(a,r,s)$. Its mirror satisfies Rudolph's criterion, so $J^-$ is strongly quasinegative, and its invariant value is $-1$ by Theorem 2(b). Joining the genus-one and genus-two cobordisms along $P(w)$ gives genus three, which is minimal since $\nu(J^+)-\nu(J^-)=3$. Hence $P(w)$ is squeezed. [Lee Rudolph, *Quasipositive pretzels*, Theorem 4.5](https://arxiv.org/html/math/9908028) · [Feller, Lewark and Lobb, *Squeezed knots*, Proposition 2.2](https://arxiv.org/html/2202.12289#S2)

For the first diagonal subfamily take $a=3$, $r=s=5$, $b=c=d=M$, and, for example, $N=M$. The determinant for odd $M\ge9$ is

$$
\left|9\cdot25\cdot M^3\left(\frac25-\frac3M\right)\right|
=9M^2(10M-75).
$$

For the second, take $a=r=s=3$ and $b=c=d=M$, with $B=(-M,3)$. The determinant is $27M^2(2M-9)$ for odd $M\ge5$. Both formulae increase strictly on their stated domains since their positive factors increase strictly. The knots are nonslice since their invariant value is $1$. In each family the only possible cancellation has magnitude $3$, and both arcs from the negative $-3$ to any positive $3$ contain a negative parameter of magnitude $M$. Those intervening negative bands survive every positive deletion, so the first opposite pair cannot become adjacent. If all positive $3$ entries are deleted, the negative $-3$ is the sole minimum. If any stays, both signs remain at the minimum. In the proof the cyclic closure of the odd block enables the cancellation. [Yury Belousov, *Explicit Formulas for the Alexander Polynomial of Pretzel Knots*, Corollary 1](https://arxiv.org/html/2502.10370v4#S2.SS1)

### Scope and obstruction

Belousov and Stepaniuk's October 2026 preprint gives the formula for mutation-invariant slice–torus invariants and for a common sign at the original minimum. Their Lemma 4 gives $[0,1]$ for every real-valued invariant on the seven-strand family above, and the connected-sum comparison raises the lower endpoint to $1$. Their Figure 7 supplies the adjacent cancellation used once a block has been separated. Feller, Lewark and Lobb establish squeezedness of the odd three-strand knots used as comparators. Correia's first mirror-cobordism edition of 6 December 2026 uses saddles that remove and add a band between the two disks. The contribution here is the oriented disk cut and negative-band completion with a genus that allows the exact values on the smaller knots to determine the value on the original separated presentation. It also gives an inequality for partitions whose comparators have only interval bounds. [Belousov and Stepaniuk, Lemma 4, Theorem 2 and Figure 7](https://arxiv.org/html/2610.24083v1#S2) · [Feller, Lewark and Lobb, *Squeezed knots*, Example 2.13](https://arxiv.org/html/2202.12289#S2) · [Correia, first mirror-cobordism edition](https://doi.org/10.5281/zenodo.24899991)

Feller, Lewark and Lobb's strong quasipositivity classification puts the seven-strand knots of Corollary 7 outside both strong quasipositivity classes. A pair of positive parameters violates the criterion on the original word, and a pair of negative parameters violates it on the mirror. The squeezing proof uses the comparison knots. [@AlmostPositive, Corollary F]

The full conjecture and the source's benchmark $P(7,3,5,-3,-5)$ remain open here. The exact-value criterion cannot by itself handle the single-surplus words in Proposition 4. Indeed, suppose the first imbalance of $w$ is $+1$ at $m$ and all entries of magnitude above $m$ are negative. If every completed block has positive first imbalance, each raw block does too, since an insertion of a negative entry only decreases its sequence in lexicographic order. The least first-imbalance threshold among the raw blocks must be $m$, since contributions at their earliest threshold cannot cancel. Every block must have its first imbalance there because none can have a positive first imbalance above $m$. The coefficient of $w$ at $m$ is then at least $k$, forcing $k=1$. The same obstruction applies to the five-strand benchmark and the single-pair tail-two normal forms. [Belousov and Stepaniuk, Conjecture 1 and §3.2](https://arxiv.org/html/2610.24083v1#S3.SS2)

### Proposition 8 {#partition-obstruction}

The earlier cyclic-word assignment that takes the value $1/2$ on the benchmark satisfies the partition inequalities of Theorem 6, including the sign-dual inequalities.

For clarity, that assignment $Z_*$ uses two tests at each positive odd threshold $t$. The first is the sign tally $C_t(v)$ on all entries of magnitude at most $t$. The second is the projected word obtained by deleting units and entries of magnitude greater than $t$ and reading each remaining parameter as the corresponding free generator or its inverse. Whether this word represents the identity is unchanged by cyclic rotation. At the first threshold where either test is nontrivial, $Z_*$ equals $1$ for positive tally, $0$ for negative tally, and $1/2$ for tally zero and a nontrivial word. For the benchmark the first such threshold is $5$: the tally is zero and the reduced word is the commutator of the generators of magnitudes $3$ and $5$. The earlier argument proves that $Z_*$ satisfies the directed word comparisons and the mirror bound. This assignment concerns cyclic words and gives no invariant on the concordance group. [Earlier directed comparison and model, 6 December 2026](#obstruction)

To prove the new inequality for $Z_*$, if any completed block has value $0$ or two have value $1/2$, the total deficit is at least $1$, so the inequality follows. Otherwise all completed blocks have value $1$, or exactly one has value $1/2$. Let $t$ be the earliest of their first thresholds and the magnitudes of the inserted bands. Before $t$ all projected block words are trivial, and no insertions have appeared, so the projected word of $w$ is their trivial product with tally zero. At $t$ each completed block's tally is nonnegative, and undoing any insertion of magnitude $t$ adds $1$ to the sum of those tallies. Thus if at least one block with value $1$ first contributes at $t$, or if an insertion occurs at $t$, the tally of $w$ is positive and $Z_*(w)=1$. This covers the case when every block has value $1$. In the remaining case only the block with value $1/2$ first contributes at $t$, and no insertion appears at $t$. The projected word of $w$ is the product of that single nontrivial word with identities. Its tally is zero, so $Z_*(w)=1/2$. This gives the claimed inequality. Since $Z_*(v^{-1})=1-Z_*(v)$ for the concordance-inverse word, it gives the sign-dual inequality as well.

## Obstructions for prescribed comparison movies

The following results restrict ways to attain the lower bound on $P(7,3,5,-3,-5)$ by comparing it to a knot of universal slice–torus value $1$. Write $s$ for the characteristic-zero Rasmussen invariant, with the Beliakova–Wehrli normalization on links. A connected pair of pants changes $s$ by at most one. Since the benchmark has $s=0$, a split and merge ending at a knot with $s=2$ must pass through an oriented two-component link with $s=1$. If there is an auxiliary fusion of that link to a knot with $s=-2$, the saddle inequality instead forces $s=-1$ and bounds $s$ of all its coherent fusions above by zero. [@BeliakovaWehrli, §§7.1–7.2, equation (7.1); @BelousovStepaniuk, Theorem 1 and §3.2]

### Proposition 9. Whole-band and disk-cut first saddles {#standard-saddle-obstruction}

Let $r,x,y$ be odd with $r>\max(|x|,|y|)$, $\min(|x|,|y|)\ge3$ and $|x|\ne|y|$. Start with either orientation of $P(r,x,y,-x,-y)$. Suppose the first saddle removes a whole twist band of the canonical two-disk surface or cuts a strip across either disk into two nonempty consecutive sectors. After any single coherently oriented merge saddle the resulting knot $J$ has $s(J)\le0$.

**Proof.** The full word has $S=\epsilon=1$ and hence $s=0$. Deleting one band exposes the intervals for a coherently oriented replacement by another odd band, as in Theorem 1. If a positive parameter other than $r$ was removed, replace it by a positive odd $R>r$. The first imbalance in the new word is negative at the removed magnitude and $S=1$. If a negative parameter was removed, replace it by $-1$. Again $S=1$ and the new least magnitude has negative sign. Each replacement gives $s=-2$ by the posers' Theorem 1 and therefore gives the auxiliary fusion.

If the removed twist is $r$, the remaining word $(x,y,-x,-y)$ is carried to its sign negation by a two-place rotation. Reflection and that rotation identify the middle link and its mirror, preserving the boundary orientations up to simultaneous reversal by the oriented movie of Theorem 1. The mirror of any coherent fusion, with simultaneous reversal if needed, is also a coherent fusion of that same oriented link. Two fusions are joined by reversing one saddle and performing the other. Knot $s$ is invariant under reversal, antisymmetric under mirroring and even. Its difference between these fusions is at most two, so $s=0$ on each. [@Rasmussen, §3 and Proposition 4.1]

For a disk cut, denote the even sector by $E$ and the odd sector by $O$. Inserting an odd band inside $E$ is a second saddle, and the two-sector construction in the proof of Theorem 6 gives $P(O)$ summed with the completed $P(E)$. Either disk may be cut by exchanging the roles of the disks in that construction. If $\epsilon(O)=-1$, insert $-1$. The two epsilons are then negative and the total sign sum is zero, so the sum has $s=-2$. If $\epsilon(O)=1$ and either sector has an imbalance below $r$, their earliest imbalances occur at the same magnitude with opposite signs, since the total counts balance below $r$. Insert $R>r$. The two epsilons are then $+1,-1$ and the total sign sum is two, again giving $s=-2$. Otherwise both sectors are balanced below $r$ and the odd sector contains $r$. A consecutive two-letter sector cannot be an opposite pair, because the two pairs are interleaved. Thus $O=(r)$ and $E$ has four letters. The prism of Theorem 6 about the singleton sector meets the surface in one lower-disk arc. The singleton with that arc closed off is the two disks joined by one band, an embedded disk, so the singleton ties a local unknot into the four-band link. Removing it gives the mirror-symmetric case above. These arguments use either choice of orientation of the source. $\square$

### Proposition 10. The marked untwisted cut and its determinants {#marked-cut}

Let $r,x,y$ be positive odd with $r>\max(x,y)$ and $x,y\ge3$. In the standard projection of $P(r,x,y,-x,-y)$ number crossing rows from zero at the top. Put an untwisted band between the inner edges of the last two boxes, between rows 1 and 2, joining the upper ends to each other and the lower ends to each other. The resulting two-component link $L_0$ has an unknotted component of linking number $+2$ with $B=P(r,x,y,-(x-2),-(y-2))$. Put
$$
u=x-2,\qquad v=y-2,\qquad q=xy+r(x+y),\qquad b=-rxy(u+v)+uvq.
$$
Then $\det B=|b|$ and $\det L_0=4|b+q(u+v)|$. In particular $L_0$ at $(r,x,y)=(7,3,5)$ has determinant $308$ and cannot be the link obtained by tying $B$ locally into $T(2,4)$, whose determinant is $828$.

**Proof.** Call the last two boxes $X,Y$. The upper join, the top connector and the top two rows in each box close a four-visit circle. The visits are over at $Y_0$, under at $Y_1$, over at $X_1$ and under at $X_0$. These are four positive intersections with the other component and there are no self-crossings, proving the unknot and linking number assertions. Removing the circle leaves the surviving strand of each box in its original column, with the lower join the top connector between the shortened boxes. This gives $B$. Its minimum magnitude has negative sign and $S=1$, so $\nu(B)=-1$ for every real-valued slice–torus invariant by the common-minimum theorem. [@BelousovStepaniuk, Theorem 2(b)]

In a checkerboard graph write $A,B_1,C,D$ for the successive regions of the first three twist boxes and $E,F$ for the regions above and below the cut. In each of the last two boxes the top two crossings face $E$ and the other crossings face $F$, with opposite region $D$ in $X$ and $A$ in $Y$. The bundles on the $A$-to-$D$ paths $AB_1CD,AED,AFD$ have signed weights $(-r,-x,-y),(2,2),(v,u)$. Deleting the unknot removes the $AED$ path. The reduced Goeritz cofactor is the signed sum of weighted spanning trees. Each tree keeps exactly one full path and deletes one edge of each of the others. The products of the full paths are $-rxy,4,uv$, and the sums of products after deleting one edge are $q,4,u+v$. Substituting gives the two displayed determinants. [@GordonLitherland, §1 and Theorem 3]

A sphere meeting the link twice around a local knot lifts to a connected-sum sphere in the double branched cover. Since $\det T(2,4)=4$ by its two-strand Goeritz cofactor, the determinant of its local knotting with $B$ is $4|b|$. Equality with $4|b+q(u+v)|$ would require $2b=-q(u+v)$, as $q(u+v)>0$. The signed values at the benchmark are $b=-207$ and $b+q(u+v)=77$. The bottom cut at the other end of the boxes is equivalent to the top cut by the horizontal half-turn. The rotation reverses row order and exchanges top and bottom connectors, preserving their orientations by odd parity. In the benchmark port labels it sends $(78,70)$ to $(85,61)$, the opposite sides of the edges at $(80,64)$, as the face-side convention is reversed. Thus it identifies the oriented links for these two cuts. [@IssaTurner, §2 and Figure 3] $\square$

### Proposition 11. Untwisted and negatively framed face bands at the benchmark {#face-band}

Fix the standard projection of $P(7,3,5,-3,-5)$. Use a simple arc in a single face with feet on distinct projected edges as the core of a coherent first band. There are 124 distinct untwisted reconnections, of which 122 have link $s=-1$ and two have $s=1$. The latter are the two equivalent cuts in Proposition 10. Every negative framing and the framing with one positive half-twist give $s=-1$, for either orientation of the benchmark.

**Proof.** The complementary faces of the connected spherical projection are disks. Within a face the core is determined up to isotopy by its two sides. There are 124 pairs for untwisted reconnection and 109 for odd parity. Odd parity swaps the long sides of the strip, so its feet have the opposite arrow compatibility to that of even parity. The exact calculations in the replay enumerate the pairs, deduplicate identical untwisted oriented reconnections and evaluate the Beliakova–Wehrli invariant. In the untwisted roster, 70 have auxiliary fusions with Seifert-graph upper bound $2\nu\le-2$. There are 52 further values $s=-1$ and two $s=1$ from the link calculation. The half-turn on the 109 odd pairs has 23 fixed pairs and 43 two-element orbits, with each of the 66 representatives at each of $t=-1$ and $t=+1$ giving $s=-1$. The half-turn preserves the oriented crossing sign of the added twist. Both positive untwisted cuts give $s=-1$ at $t=-2$. The numerical link results in these base cases agree over $\mathbb Q$ and $\mathbb F_2$. [@BelousovStepaniuk, Lemma 3 and equation (3); @Lewark, Theorem 5; @Schuetz, §§2–4]

For fixed feet the link invariant is nondecreasing in the signed twist count $t$ within each parity class. To compare $t$ and $t+2$, change a negative crossing to positive and cancel a Reidemeister II pair on the appropriate diagram. At $t=-1$ only the crossing change is needed. This is the crossing-change inequality for $(s+\ell-1)/2$ on $\ell=2$ components. Every coherent split has $s\ge-1$ by the saddle bound. Monotonicity then extends the base cases at $-1$ and $-2$ to all lower framings in the corresponding parity classes. The other untwisted cuts already have $s=-1$ at zero. Simultaneous reversal exchanges the two canonical classes defining link $s$. Every coherent fusion from an intermediate with $s=-1$ ends at a knot with $s\le0$. [@CavalloCollari, Example 2.3 and Proposition 2.10; @BeliakovaWehrli, §§7.1–7.2] $\square$

### Proposition 12. Strong concordance obstruction after the marked cut {#strong-concordance}

Use $L_0$ and $B$ from Proposition 10 and assume $x\ne y$. If $x+y$ is divisible by 8, no admissible $r$ gives a link strongly concordant to a two-strand torus link with knots tied locally into its components. For any fixed distinct $x,y$, at most $O_{x,y}(\sqrt{X})$ odd $r\le X$ with $r>\max(x,y)$ can pass the square-class test for that strong concordance.

**Proof.** For a link of nonzero determinant, strong concordance gives marked $\chi$-concordance by choosing the two ends of the same annular component as marked components. The connected sum of the double branched covers, with the first orientation reversed, bounds a rational homology ball. Its finite first homology has square order, by Poincaré–Lefschetz duality and the long exact sequence of the pair. Thus strong concordance preserves the square class of the determinant. The same argument for each annulus shows invariance of the individual component determinant classes. For an oriented two-component link $L=L_1\cup L_2$ with nonzero determinant and nonzero linking number $\ell$, the square class
$$
\left[\frac{\det L}{\det L_1\det L_2}\right]
$$
is consequently a strong concordance invariant. Tying local knots into the components leaves the quotient unchanged, by the connected-sum sphere argument in Proposition 10. Linking number is preserved by strong concordance, so the underlying torus link in a proposed local model must have determinant $2|\ell|$. The necessary square condition for $\ell=2$ and the values in Proposition 10 is that $|bf|$ be a square, with $f=b+q(u+v)$. [@DonaldOwens, Proposition 2.6 and §3; @GollaLarson, §2.1]

Expanding gives $b=C-Ar$ and $f=N-Dr$, with
$$
C=xyuv,\qquad A=2(xu+yv),\qquad N=xy(xy-x-y),\qquad D=(x-y)^2.
$$
Both $b,f$ are odd. If $x+y\equiv0\pmod8$, then $xu$ and $yv$ are $3,7$ modulo 8 in some order. Thus $b\equiv1\pmod8$. Since $q$ is odd and $u+v\equiv4\pmod8$, we have $f\equiv5\pmod8$. The absolute value of the product is $3$ or $5$ modulo 8, excluding a square.

For fixed $x,y$ the identity
$$
Af-Db=AN-DC=(u+v)\big(Axy+(x+y)C\big)>0
$$
bounds every common divisor of $b,f$ by divisibility into this fixed integer $R$. If $|bf|$ is square, every prime of odd valuation in $f$ divides $R$. Hence $|f|$ equals $dm^2$ for a squarefree divisor $d$ of $R$. There are $O_{x,y}(\sqrt{X})$ such values up to $N+DX$, and $|N-Dr|$ takes each at most twice. $\square$

For the 23 marked positive untwisted, $+2$ and $+3$ face-band diagrams in the bundled roster, the same square test excludes 11 from strong concordance to their locally knotted torus-link model. The replay computes both Goeritz cofactors, the component cofactors and the linking numbers from the diagrams. Exactly the 12 marks of determinant $450$ and linking number 1 pass the square test. This is a count of marked diagrams. The square test alone gives a necessary condition.

### Proposition 13. Signed surgery test for trefoil fusion {#trefoil-screen}

In a roster of 103 marked two-component first-saddle diagrams for the benchmark with recorded characteristic-zero link $s=1$, 102 cannot be fused to the positive trefoil by any coherent band. The $+2$ half-twist cut at $(80,64)$ survives the necessary tests. It has determinant 758 and linking number $+3$. At the twenty marked determinant-450 levels with primary rank two at both 3 and 5, every coherent knot fusion has determinant divisible by 15. The roster consists of 23 positive standard-projection marks and 80 marks in specified altered projections. Its members and their orientation labels are the inputs to this test.

**Proof.** A double-branched-cover lift of a band is distance-one filling. The trace attaches a single 2-handle and extends an integral surgery presentation $G$ of one end to a symmetric matrix
$$
B=\begin{pmatrix}G&v\\v^{\mathsf T}&b\end{pmatrix}
$$
for the other. The inverse surgery matrices present their respective torsion linking pairings with the same overall sign. Reduction modulo a prime shows that the nullity increases by at most one. At any prime not dividing $\det G$, elimination of the original block over $\mathbb Z_{(p)}$ leaves a single scalar $\delta=b-v^{\mathsf T}G^{-1}v$, with $|\delta|=|\det B|/|\det G|$. The resulting primary group is cyclic with pairing presented by $1/\delta$. In particular, if the link has primary rank two at 3 and 5 then the order of the knot cover is divisible by both primes. [@LidmanMooreVazquez, §2.2, §5.1 and Figure 10; @GordonLitherland, Theorem 3 and §5]

For a coherent saddle the cover signature is $\sigma(L)-\sigma(J)$ with the cover oriented from $J$ to $L$. This follows by capping the branch surface at both ends by pushed-in Seifert surfaces, using zero normal Euler number of the closed oriented branch surface in $S^4$ and additivity of signature. The trace has rank one when the two orders are finite, so this signature difference is $\pm1$. In the raw checkerboard orientation used here the trefoil pairings of $\left(\begin{smallmatrix}2&-1\\-1&2\end{smallmatrix}\right)$ and $(-3)$ both have class $-1/3$. The $+3$ trefoil cover convention has $+1/3$, so the checkerboard convention reverses the cover orientation. With $G=(-3)$ and $d=\det L$, put $\varepsilon=\sigma(J)-\sigma(L)$, where $\sigma(J)=-2$. Up to handle slide and change of attaching-circle orientation, $v=0$ when $3\mid d$ and $v=1$ otherwise, by the congruence $\det B\equiv-v^2\pmod3$. The unique candidate second diagonal is $(\varepsilon d-v^2)/3$, and nonintegrality excludes the band. [@OwensStrle, Lemma 10.1; @LidmanMooreVazquez, Lemmas 2.1 and 2.4]

At an odd prime the computation diagonalizes the nonsingular checkerboard presentation over $\mathbb Z_{(p)}$, splitting off a unit after scaling by the least valuation at that step. For each positive exponent $k$ it records the rank and determinant square class of the associated unit factors of the primary form. These are intrinsic invariants on $T[p^k]/(T[p^{k-1}]+p T[p^{k+1}])$, where $T$ is the $p$-primary group and the form is multiplied by $p^k$ and reduced modulo $p$. At 2 all comparisons used in the test have cyclic primary groups. An inverse-matrix diagonal cofactor prime to 2 gives the numerator, up to multiplication by a unit square. Both checkerboard colors give the same result. Region-matrix signature at $-1$ gives $+1$ for the determinant-100 diagrams and $-1$ for every other row. [@CimasoniFerrettiLiu, Theorem 1(i)–(ii)]

| Link determinant | Marks | Obstruction to positive trefoil |
| --- | ---: | --- |
| 100 | 3 | Signature |
| 242 | 6 | Signed 11-primary pairing |
| 308 | 4 | Signed 11-primary pairing |
| 450 | 80 | Primary ranks |
| 468 | 4 | 3-primary rank |
| 578 | 4 | Signed 17-primary pairing |
| 752 | 1 | Signed 2- and 47-primary pairings |
| 758 | 1 | Passes the necessary tests |

The necessary matrix for the last row is $\left(\begin{smallmatrix}-3&1\\1&-253\end{smallmatrix}\right)$. Its form matches the observed pairing at 2 and 379. The computation reconstructs the marked diagrams and verifies the matrix entries and local forms with exact arithmetic, including 14 control splits from the positive trefoil. $\square$

### Proposition 14. The determinant-450 links and taut surfaces {#taut-surfaces}

Among the 80 marked $s=1$ links of determinant 450 and linking number $+1$ in Proposition 13, 60 admit no single band to any knot whose determinant has valuation one at 3 or 5. All 80 have connected Seifert genus two. If a coherent band fuses one of the remaining twenty links to a knot of genus at most two, a genus-two Seifert surface of the link realizes the band.

**Proof.** If the $p$-primary group of the link cover is cyclic of order $p^e$, split the symmetric surgery presentation over $\mathbb Z_{(p)}$ into an invertible block and a scalar $\delta$ of valuation $e$. Eliminate the invertible block in the distance-one presentation as well. Up to a local unit the new determinant is $\delta a-c^2$, where $a,c$ are the remaining entries. A valuation below $e$ must come from $c^2$ and is even. For the 60 diagrams the primary groups at 3 and 5 are cyclic of orders 9 and 25. The computed ranks come from the two Goeritz presentations and separately from Fox coloring. The other twenty have rank two at both primes.

Both Fox cofactors on each diagram give the one-variable Alexander polynomial, up to Laurent units,
$$
(1-t)(2t-1)(t-2)(3t-2)(2t-3).
$$
For an $n$-crossing planar diagram the cofactor has degree at most $n-1$, so $n$ exact integer evaluations determine it by interpolation. The replay compares two cofactors and checks the values at $-3$ and $-1$ as extra points. Its breadth five implies genus at least two, because the form $V-tV^{\mathsf T}$ on a connected genus-$g$ surface for two components has size $2g+1$. The oriented Seifert smoothing gives genus two on 48 marked diagrams. A single recorded Reidemeister III on each of the other 32 gives a diagram with that genus. The separate oriented PD smoothing permutation returns the same circle counts. [@BoyerGordonHu, §1]

Nonzero linking number forces any oriented Seifert surface with no closed components to be connected. Thus $\chi(L)=-4$. A knot of genus at most two has $\chi(J)\ge-3$, so $\chi(L)\le\chi(J)-1$. Deruelle, Miyazaki and Motegi's coherent-band theorem gives a taut surface for $L$ containing the specified band. The surface attains $\chi(L)$ and has genus two. Cutting along the band from one boundary component to the other gives a connected genus-two surface for the knot. The choice of taut surface can depend on the band. [@DeruelleMiyazakiMotegi, Theorem 6.6 and Remark 6.7] $\square$

### Proposition 15. The remaining link is non-quasi-alternating {#jones-obstruction}

The link of determinant 758 in Proposition 13 is non-quasi-alternating. Let $A$ be the Kauffman bracket variable and use the orientation induced by the marked saddle. The coefficients of the writhe-normalized bracket, in order from degree $-38$ to $58$ in steps of four, are
$$
\begin{gathered}
-1,4,-11,23,-40,60,-78,88,-85,62,-24,-31,87,\\
-139,174,-186,179,-151,117,-80,48,-26,11,-4,1 .
\end{gathered}
$$

**Proof.** Reconstruct the 25-crossing oriented planar diagram from the standard pretzel word and the $+2$ half-twist saddle on the two marked sides. Its writhe is $-5$. For a state of the complete smoothing, with $p$ first smoothings, $q$ second smoothings and $c$ circles, its contribution is $A^{p-q}(-A^2-A^{-2})^{c-1}$. The exact program groups partial states by how they pair open edges. For each new crossing, append the two possible smoothings, multiply by $A$ or $A^{-1}$ and multiply by $-A^2-A^{-2}$ for each closed circle. Sum polynomials with the same open-edge matching. At the empty final frontier divide by one circle factor and multiply by $(-A)^{-3w}$, with writhe $w$. The replay uses the marked input and also evaluates in reverse crossing order. It checks the coefficient list against the graded Euler characteristic of the stored Khovanov calculation. [@Kauffman, §2, Theorem 2.6 and Remark 2.7]

The absolute coefficient sum is 1710, while setting $A^4=-1$ gives absolute value 758. By thinness of reduced integral Khovanov homology for a quasi-alternating link, each quantum degree receives terms from at most one homological degree. Thus its absolute coefficient sum would equal the absolute alternating evaluation, since the nonzero groups lie on one $j-2h$ diagonal. This contradicts the two computed values. Quasi-alternatingness of an intermediate link is a sufficient hypothesis in the corresponding branched-cover surgery test. The unmatched trefoil fusion question for this link remains open. [@ManolescuOzsvath, Theorem 1 and definition of $\sigma$-thinness; @LidmanMooreVazquez, Proposition 4.1] $\square$

### Proposition 16. The Hopf candidates and their norm polynomial {#hopf-norm}

On the 12 standard-projection marks of linking number $+1$ and determinant 450 in Proposition 12, the common two-variable Alexander polynomial up to Laurent units is $F(x,y)F(x^{-1},y^{-1})$, with
$$
F=s^3-ps-2ps^2+p^2+p^2s,qquad s=x+y,quad p=xy .
$$
The two-color signature and nullity equal those of the positive Hopf link at every point of $(S^1\setminus\{1\})^2$ except the six zeros of that polynomial. These calculations are consistent with the proposed Hopf concordance.

**Proof.** From each reconstructed oriented diagram form the two-color Fox matrix. Each crossing has nonzero coefficients $(x_o,-1,1-x_u)$ or $(1,-x_o,x_u-1)$ in the under-in, under-out and over columns, using the meridian variables of the over and under strands. The Fox identity makes the cofactor vector proportional over the fraction field to the column factors $x_i-1$. The two colors occur, so their gcd is 1. Dividing by the deleted column factor gives the Alexander polynomial up to units. With $n$ crossings the quotient has degree at most $n-1$ in each variable. Two choices of cofactor are evaluated with integer arithmetic and interpolated on $n$ consecutive values in each variable. Comparison after centering and sign normalization gives the displayed factorization on all 12 diagrams. The region determinant gives a separate check at 36 evaluations. This factorization meets the norm condition for strong concordance to the Hopf link in Kawauchi's Theorem B. [@Kawauchi, Theorem B and Lemma 1.2]

For unit $x,y$ choose $a^2=xy$ and write $U=a+a^{-1}$ and $V=(x+y)/a$, both real in $[-2,2]$. Then
$$
a^{-3}F=V^3-2V+a(1-2V^2+UV).
$$
If $a$ is nonreal a zero requires $V=0$ or $V=\pm\sqrt2$ and $1-2V^2+UV=0$. The first value gives 1 and the other values require $UV=3>2\sqrt2$. Thus zeros have $xy=1$. At $(t,t^{-1})$ the factor is $z^3-2z^2+1=(z-1)(z^2-z-1)=t^{-3}\Phi_6(t)\Phi_{10}(t)$ for $z=t+t^{-1}$. These give six points. The symmetric region matrices are nonsingular off these points by the Conway-function formula. The complement of six interior points in $(S^1\setminus\{1\})^2$ is connected, so the signature and nullity are constant there. At $(-1,-1)$ the exact region inertia gives signature equal to the monochromatic writhe and zero nullity, hence link pair $(0,0)$. A two-disk, one-clasp $C$-complex gives the same pair for the positive Hopf link. [@CimasoniFerrettiLiu, Theorem 1(i)–(ii) and §2.1] $\square$

### Proposition 17. Colored signature at changed-projection saddles {#colored-signature}

The six determinant-242 and four determinant-578 changed-projection marks identified in the replay cannot be strongly concordant to the positive Hopf link, even by locally flat annuli. They have two-color signature $2$ at $\omega=(-1,(7+24i)/25)$.

**Proof.** Construct the marked saddle after the recorded inverse Reidemeister II and optional Reidemeister III, simplify by the recorded decreasing moves and color the two components separately. The replay names the ten marks and uses exact symmetric congruence elimination on their reduced region matrices with upper-half-circle square roots $i$ and $(4+3i)/5$. The inertia and monochromatic writhe give signature and nullity $(2,0)$ in all ten cases. Both coordinates of $\omega$ reduce to 1 modulo $(1+i)$ in $\mathbb Z[i,1/25]$, so every integral Laurent polynomial with augmentation $\pm1$ evaluates to 1 in the residue field $\mathbb F_2$. Thus $\omega$ is a non-concordance-root point, where locally flat colored concordance preserves signature. The positive Hopf link has signature zero from its two-disk, one-clasp $C$-complex. [@CimasoniFerrettiLiu, Theorem 1(i); @ConwayNagelToffoli, Definition 2.14 and Corollary 3.13] $\square$

## Surface cuts and visible tangle replacements

### Proposition 18. Single-passage cuts on twelve displayed surfaces {#single-passage}

On the twelve displayed genus-two checkerboard surfaces for the determinant-450 marks in Proposition 14 whose cofactor equations have an integral solution, no embedded spanning arc traversing each band at most once cuts the surface to a knot isotopic to $P(-9,-3,1)$, equivalently $P(-7,-1,-1)$.

**Proof.** The checkerboard disk-and-band presentation has five independent oriented complementary face circuits, obtained by omitting one face from the relation that their sum is zero. The Seifert matrix $V$ is the corresponding directed Laplacian minor. An oriented spanning arc from one boundary to the other defines an integral intersection functional $\phi$ with $\phi(d)=1$ after orienting it suitably, where $d$ is the boundary class of one component. The cut surface has homology $\ker\phi$ and the restricted Seifert form. Append $d$ to a basis of $\ker\phi$ to see that its polynomial is
$$
\phi^{\mathsf T}\operatorname{adj}(V-tV^{\mathsf T})\phi .
$$
It is reciprocal about degree two and has value 1 at $t=1$. Equality with the comparators' $4t-7t^2+4t^3$ is therefore equivalent to constant coefficient zero and evaluation $-15$ at $t=-1$. [@SilverWilliams, Theorem 1.1 and Figure 2; @BelousovAlexander, Corollary 1]

The replay enumerates every marked choice of starting and ending boundary edge and every route through distinct bands. Within each disk its required chords are simultaneously disjoint precisely when no pair has alternating endpoints. Contributions to the intersection functional come from the two foot faces and from each passed band. Each band contributes the entry disk sign to both adjacent complementary face circuits, since the half twist reverses transverse sides and the circuits run in opposite longitudinal directions. The starting foot contributes minus its disk sign and the ending foot plus its disk sign to their adjacent faces. Direct restriction to an integer basis of $\ker\phi$ gives an independent check of the signed polynomial test. Of 355,208 marked arcs, 840 pass. Draw the two new longitudinal lines along each passage, replacing the original two boundary strands with a four-strand half twist. Connect the new lines along the specified disk chords. The planar orientation and component counts are checked after each cut. The 18 distinct reduced oriented diagrams have the same normalized Jones residues $(777233,737144)$ at $A=2,3$ modulo 1000003. Both references have $(2383,936237)$. The replay checks three small reference diagrams by direct state summation and the cut diagrams with reversed frontier order. The different residues exclude isotopy. [@Kauffman, §2, Theorem 2.6 and Remark 2.7] $\square$

### Proposition 19. Two-passage cuts on the same twelve surfaces {#two-passage}

On the twelve surfaces of Proposition 18, no embedded spanning arc with at most two longitudinal passages per band, up to removing disk turnbacks, gives a genus-one alternating knot of universal slice–torus value $1$.

**Proof.** Each chord between endpoints on the same band end bounds a disk with the intervening boundary interval. Sliding over that disk and through the two-passage band removes the turnback within the passage bound. A degree-two disk without a foot therefore pairs equal multiplicities on its two bands and reverses the order of the endpoints, allowing it to be suppressed in the census. The compressed connected graph has cycle rank five. Edges of odd multiplicity have the feet as their mod-two boundary, giving 32 patterns for each pair of foot disks. Assign multiplicity one to odd edges and zero or two to the others. In each remaining disk enumerate the noncrossing chord matchings by matching the first endpoint with each possible partner and matching the two intervening sublists. Following the route from the first foot must visit every passage and end at the second foot. The computation counts 17,199,220 marked arcs, checks the functional as in Proposition 18 and uses the signed, reciprocal cut polynomial in the same normalization.

An alternating genus-one comparator with $s=2$ has nonzero signature; its rank-two symmetrized Seifert matrix has positive determinant. Its cut polynomial thus has zero constant coefficient and negative value at $t=-1$. The only values in this census are $-15$ and $-75$. For the reference list, an alternating genus-one knot is, up to mirror, a genus-one two-bridge knot or a same-sign odd pretzel triple. For two-bridge $K(m,n)$ the determinant is $|4mn+1|$ and the order of $m,n$ may be exchanged. The products are $-4$ and $-19$, giving $7_4,9_2$ at determinant 15 and the twist knot represented by $P(-37,-1,-1)$ at determinant 75. For a pretzel triple $p\le q\le r$ of positive odd magnitudes use $pq+qr+rp=D$. At $p=1$ the equation is $(q+1)(r+1)=D+1$, and otherwise $3p^2\le D$ and $q^2+2pq\le D$. This gives $(1,1,7),(1,3,3)$ at 15 and $(1,1,37),(3,3,11),(5,5,5)$ at 75. All references and their mirrors enter the Jones comparison. [@Rasmussen, Theorem 3; @Stoimenow, Corollary 2.3; @HakamataTeragaito, §1 and Figure 1; @LiYe, Table 1, rows 6 and 9; @MendozaEtAl, §3 and Theorem 3.2; @BelousovAlexander, Corollary 1]

With two passages the reconstruction uses the six-strand half twist, the same reversal of all the longitudinal strands as with one passage. Among the 37,458 marked arcs passing the signed Alexander filters, 27,643 at determinant 15 give 346 distinct reduced diagrams and 9,815 at determinant 75 give 85. The respective sets have 11 and 3 distinct Jones residue pairs, with no reference match. The replay checks all retained chords and restricted forms, independently reconstructs the compressed inputs with at most 18 passages in the uncompressed diagrams, and checks all resulting Jones residue pairs with reversed frontier order. This finite enumeration concerns the twelve specified surfaces. $\square$

### Proposition 20. Visible Conway circles and listed projected cores {#conway-cuts}

Write $L$ for the determinant-758 oriented link of Proposition 13, with its recorded 25-crossing projection. Rational replacement at distance one in a rational side of any visible Conway circle in this projection cannot give the positive trefoil by a coherent band. The positive trefoil is also excluded for all coherent framings on 15,483 marked cores of this projection and on 39,501 marked cores of 107 specified changed projections.

**Proof.** The connected projection graph has 50 edges and no two-edge cut, checked by deleting each pair. A visible Conway circle meeting both crossing sets intersects precisely four distinct edges between the sets, since otherwise parity on edges would give at most a two-edge cut. Each crossing-containing piece of a side needs at least four connecting edges. Consequently both sides are connected and the four crossing edges form a bond. Its dual is a simple four-cycle, and conversely each such cycle separates the tangles. Dual traversal and deletion of all 230,300 edge quadruples give the same 68 bonds. On 65 of these, peeling off adjacent boundary half twists reduces one side to a single crossing, certifying a rational tangle. The other cannot be rational, since the original link has a component of determinant 207 and both components of a two-component two-bridge link are unknots. A crossing-free side is rational and the same knotted-component argument applies to its opposite. [@BakerBuck, §§1–2.2]

For five of the six sides of the other three bonds, a recorded crossing-free closure has a two-edge splitting cut with each summand of finite homology order greater than one: the order pairs are $(7,3),(5,58),(7,15),(7,58),(3,5)$. The cover of the closure has a noncyclic free-product fundamental group and thus cannot be a filling of the solid-torus cover of a rational tangle. On the sixth side the two crossing-free closures have orders 58 and 32. Their filling slopes form a basis, so a primitive solid-torus meridian would give coprime orders. This certifies the remaining nonrational side. [@GordonLitherland, Theorem 3 and §5]

On the certified rational side, pass through the peeled endpoint half twists, and push the last crossing into a collar on adjacent endpoints. The distance-one fillings are all framings of the band connecting the two remaining parallel strands, with its core in their common face. On the covering torus a half twist acts by a meridional Dehn twist, parametrizing the distance-one slopes, and coherence selects the permitted parity. A coherent band joining strands of one component splits it and leaves the other, so only intercomponent cores matter. For a fixed projected fusion core let $J_j$ add $j$ positive full twists to a reference coherent framing. A crossing change followed by Reidemeister II compares neighboring framings, and the oriented smoothing slides back to $L$. Thus
$$
\nabla_{J_{j+1}}(z)-\nabla_{J_j}(z)=z\nabla_L(z).
$$
At $t=-1$ and $z=2i$ the step has absolute value $2\det L=1516$. The determinant family is $|a+1516j|$ for a signed integer $a$. The absolute determinant at the next framing determines the sign of $a$ if needed. No same-face intercomponent core in the recorded projection passes the determinant-three test. This proves the visible-circle statement. [@BakerBuck, §2.2; @LidmanMooreVazquez, §5.1 and Figure 10; @Conway, §6, first skein identity]

For the further core menu, the original projection uses simple dual paths of length at most three. The changed projections use one inverse Reidemeister II meeting the small component, then at most two decreasing Reidemeister I/II or Reidemeister III moves. They are deduplicated by oriented planar relabeling and use dual paths of length at most one. For each path the program enumerates both choices at every crossed edge and feet on distinct components. The same framing test gives 90 determinant-three descriptions in the original projection and 150 in the changed projections. Their respective eight and five distinct Jones residue pairs differ from $(264573,499090)$ for the positive trefoil at $A=2,3$ modulo 1000003. This excludes every coherent framing on these cores. $\square$

### Proposition 21. Cuts on the displayed surface of the determinant-758 link {#displayed-758}

The determinant-758 diagram of Proposition 20 has an oriented checkerboard surface of genus two. No spanning arc on that particular surface with at most two longitudinal passages per band, up to disk turnback removal, cuts it to the positive trefoil.

**Proof.** There are 21 Seifert circles and 25 crossings, all smoothed circles of a single checkerboard color. The resulting connected surface has Euler characteristic $-4$. The breadth-five Alexander polynomial from two Fox cofactors makes the surface taut by the genus argument of Proposition 14. In the complementary face order with least darts $1,3,31,43,62,64$, omit the last face. The directed dual Laplacian gives
$$
V=\begin{pmatrix}
-1&3&0&0&-1\\
4&-5&1&0&0\\
0&2&-4&2&0\\
0&0&3&-1&-1\\
-2&0&0&0&3
\end{pmatrix},\qquad d=(1,1,1,1,1)^{\mathsf T}.
$$
The intersection functional and signed normalization of Proposition 18 make the trefoil polynomial $t-t^2+t^3$ equivalent to constant coefficient zero and evaluation $-3$ at $t=-1$. The two-passage enumeration of Proposition 19 gives 567,418 marked arcs and 702 matches to this filter. They all have functional $(0,2,2,-1,-2)$. The replay validates the unreduced chords and restriction, independently checks all 13,102 one-passage arcs, and reconstructs the 702 retained cuts. Their 37 reduced signed oriented diagrams give four Jones residue pairs, each distinct from the trefoil's. The assertion is confined to this displayed surface and arc menu. [@SilverWilliams, Theorem 1.1 and Figure 2; @Kauffman, §2] $\square$

### Proposition 22. Khovanov necessary conditions for the two relative orientations {#dot-test}

Let $L^{-}$ be $L$ with one component reversed. Any coherent fusion of $L^{-}$ to a knot $J$ requires nonzero unreduced $\operatorname{Kh}^{h,j}(J;\mathbb F_3)$ at $(-5,-17),(-4,-13),(0,-7)$. A quasi-alternating such knot has signature $+6$. With the orientation of Proposition 13, the required bidegree from this test is $(0,1)$, which the positive trefoil meets. It also passes the filtered tests over $\mathbb F_2$ and $\mathbb F_3$ and the graded test over $\mathbb Z/4$ used below.

**Proof.** The fusion and its reverse induce Khovanov maps of bidegree $(0,-1)$. Their composite on the two-component link is the sum of the two foot-dot actions, up to overall sign, by the local neck-cutting relation. Equivalently, on each resolution the local multiplication and comultiplication have composite equal to the sum of the two dot maps. Moving a point past one crossing changes the sign of its unsigned dot action on homology, by the opposite saddle chain homotopy on the two-resolution complex. Sign each dot according to the checkerboard color on the left of the oriented strand. That color changes when the point passes a crossing. Both feet of a local coherent band see its face on the same side. Reidemeister moves in disks away from the marks identify the signed actions, so for a given relative orientation this gives the same sum up to overall sign. A rank $r$ on source bidegree $(h,j)$ must factor through dimension at least $r$ at $(h,j-1)$ on the fusion knot. [@BarNatan, Theorem 4 and §§6.1 and 9.1; @GujralLevine, Figure 3 and Proposition 3.7; @Sano, Proposition 3.1]

The marks $(7,90)$ and $(61,97)$ have the same oriented face side and $(1,90)$ and $(72,94)$ have opposite sides. Cut at the two marks and close by two copies of the original pairing. The resulting cone has the copies in relative degrees $(0,0)$ and $(1,2)$, with the two signed dots on the closing arcs. If $b_{h,j}$ is the ordinary link dimension and $c_{h,j}$ the cone dimension, the cone exact sequence gives
$$
c_{h,j}=b_{h,j}+b_{h-1,j-2}-r_{h,j}-r_{h-1,j}.
$$
The compiled tangle computation and exact elimination give rank one at source $(0,2)$ in the original orientation. In that normalization before regrading, the other sign has rank one at $(1,2),(2,6),(6,12)$. Reversing one component increases the negative crossing count by six, shifting these grades by $(-6,-18)$. The first saddle's quantum degree $-1$ gives the stated required knot groups. The two diagonals $j-2h=-7,-5$ force $\sigma(J)=6$ for a quasi-alternating knot, since the unreduced groups are on $j-2h=-\sigma(J)\pm1$ by reduced thinness and the reduced-to-unreduced sequence. [@ManolescuOzsvath, Theorem 1 and definition of $\sigma$-thinness]

For the filtered Bar–Natan specialization with $X^2=X$, the tube action is $X_p+X_q-1$ and moving a point through one crossing replaces $X$ by $1-X$ up to filtered homotopy. The image from $F_jC(L)$ to $F_{j-2}C(L)$ must factor on homology through $F_{j-1}C(J)$. The replay checks every integral cutoff and finds no violation for the original orientation and positive trefoil. In the graded test over $\mathbb Z/4$ the cone sequence recovers image orders and the same comparison of orders gives no violation. An independently implemented enhanced-state cube checks the four actual reverse-band controls and their cones. The two sets of target marks and the explicit reversed grading are checked with the same tangle engine. The computed reduced mod-2 dimension 2270 gives the branched double-cover Floer rank bounds $758\le\mathrm{rk}\,\widehat{HF}\le2270$, by the spectral sequence and the order of its first homology. These tests leave the original-orientation trefoil fusion open. [@Alishahi, Lemmas 2.2–2.4; @OzsvathSzaboCover, Theorem 1.1] $\square$

## Verification and replay {#verification}

The general claims have written proofs. The mirror, squeezing, five-strand and connected-sum arguments received separate AI mathematical reviews. An independent AI review checked the corrected consolidation and its supporting obstructions. The computations check finite boundary incidence, word comparisons, arithmetic, and sampled invariants. No theorem in this edition has been formalized in Lean, and human expert verification remains pending. The sampled invariant values depend on the input diagrams and the backend knot-to-complex and link-homology implementations. A separate filtered-complex replay computes $\tau$ over $\mathbb{F}_2$ from the supplied data by filtered elimination. The finite diagram search ranges over its specified strip routes and endpoint recognition tests.

The programs and expected outputs are bundled in `verification/`. Each command below runs from that directory using Python 3.14.4. The bundled replay script uses `nice -n 10`, verifies SHA-256 digests, and compares outputs byte for byte. Historical timings in the data files were recorded on Linux x86-64 on an Intel Core i5-10400 host. Backend versions, exact input files and additional commands appear in [the replay guide](verification/REPLAY.md).

### Mirror movie {#replay-mirror}

The authored signed-port reconstruction checks the 84 strict five-strand examples and records the benchmark's movie. The independent computation tests 1,616 movies over 364 even words of lengths 2, 4, 6 and 8. The incidence algorithms trace the two orientations and the cyclic identification. Expected outputs are `data/mirror-movie.json` and `data/independent-ports.txt`.

```sh
nice -n 10 python3 -I -B code/verify_mirror_movie.py |
  diff -u data/mirror-movie.json -
nice -n 10 python3 -I -B code/redteam_mirror_ports.py |
  diff -u data/independent-ports.txt -
```

### Squeezing checks {#replay-squeezing}

The authored word checker covers 250 five-strand inputs and 500 orientation checks across the pair of saddles. The independent checker tests 17,476 words and finds 268,266 admissible cancellation trails. It checks the reserved gap, both endpoint genus counts and the example arithmetic. The four recorded $(\tau,s_3)$ pairs on the two examples and their comparators are $(0,0),(0,0),(1,2),(1,2)$. The filtered-complex replay recovers the first coordinates. [Input diagrams and invariant output](verification/data/stage2-invariants.jsonl) · [Numeric cross-checks](verification/data/stage2-numeric-checks.json)

```sh
nice -n 10 python3 -B code/stage2_word_checks.py |
  diff -u data/stage2-word-checks.json -
nice -n 10 python3 -B code/check_squeezing_independent.py |
  diff -u data/squeezing-independent.txt -
nice -n 10 python3 -B code/tau_certificate.py \
  --replay data/stage2-tau-certificates.jsonl |
  diff -u data/stage2-tau-replay.txt -
```

### Five-strand checks {#replay-five}

The authored checker covers 33,288 odd words and 90,272 monotone moves for the reduction, 21,070 matching-sign five-letter words, and 99 determinant controls. The independent checker uses occurrence-level matching and both cyclic orientations. It checks 42,140 sign-aligned five-letter words and 58,697 positive-first-imbalance words for the reduction, and verifies 499 determinants. HFK Calculator and KnotJob give $(\tau,s,s_3)=(0,0,0)$ on the sampled $K_b$ and its paired comparator for $b=5,7$. Signed trefoils give $(1,2,2)$ and $(-1,-2,-2)$. The four samples and two trefoils took 82.85 seconds wall time in the recorded run. [Invariant inputs and replay](verification/REPLAY.md) · [Recorded invariant values](verification/data/stage3/five-strand-controls.jsonl)

```sh
nice -n 10 python3 -B code/stage3_normal_form.py |
  diff -u data/stage3/normal-form.json -
nice -n 10 python3 -B code/check_five_independent.py |
  diff -u data/five-independent.txt -
```

### Directed comparison checks {#replay-obstruction}

The word-model test in `code/stage2_word_checks.py` checks 1,092 words and 71,313 directed moves. Its full obstruction is the written proof. The separate diagram experiments use the benchmark $P(7,3,5,-3,-5)$. The earlier single-crossing strip run retains 19,781 labeled endpoint diagrams. The later runs test 180,068 depth-two, 117,164 planar-twisted and 230,256 targeted two-saddle movies. The largest certified diagrammatic lower bound in these searches is 0 for $2\nu$, below the needed 2. Knot Floer and characteristic-zero checks return $(\tau,s,s_3)=(0,0,0)$ on all 16 selected compact endpoints and the benchmark. [Search parameters, controls and saved outputs](verification/REPLAY.md)

### Disk cuts and seven-strand controls {#replay-block}

The signed-port replay checks 1,365 partitions of odd lengths through 11 and 194 determinant formulae. It also checks the restricted word assignment on 787,542 completed partitions. A separate disk-sector traversal traces each boundary after every saddle, then cuts and splices the oriented summand circuits. It checks all internal insertion gaps on 25,810 oriented movies of odd lengths through 13. These finite computations check incidence and arithmetic. The separating spheres and cobordism in Theorem 6 are justified by the written argument.

The Knot Floer samples give $\tau=1$ on $P(3,3,-5,-5,-3,-5,3)$ and on the two strict-minimum samples with $M=7,9$. The graded Euler characteristics recover determinants $675$, $2205$ and $10935$. The supplied filtered complex for the first sample has 6,803 generators and 48,074 vertical arrows. The replay computes $\tau=1$ over $\mathbb F_2$ from those data. KnotJob gives characteristic-zero $s_3=2$ on the three tested three-strand comparators. Direct characteristic-zero calculations on the seven-strand inputs reached their time limits. The replay guide specifies engines, versions, exact diagrams and timing. [Replay guide](verification/REPLAY.md#disk-cuts-and-seven-strand-controls) · [Recorded outputs](verification/data/block/controls.json)

```sh
nice -n 10 python3 -B code/stage5_block_comparison.py movie |
  diff -u data/block/movie.json -
nice -n 10 python3 -I -B code/stage5_sector_check.py |
  diff -u data/block/sector-check.json -
nice -n 10 python3 -B code/tau_certificate.py \
  --replay data/block/tau-compact.jsonl |
  diff -u data/block/tau-compact-replay.txt -
```

### First saddles and the determinant family {#replay-saddles}

The first-saddle replay uses oriented ports and two checkerboard cofactors. Its finite arithmetic checks include 448 signed words, 1,792 twist replacements, 4,480 disk cuts and 287 family Goeritz reconstructions. The written proofs establish the family statements. The pinned KnotJob executable recomputes the link $s$ values from the supplied diagrams in characteristic zero and characteristic two. Its computations are also tested against signed trefoils and the separate planar and graph-bound calculations.

For Proposition 12 the saddle replay recomputes the determinant quotient test on the 23 marked diagrams and checks the family formulas and the modulo-eight obstruction on finite controls. The density bound follows from the written common-divisor argument.

```sh
bash replay-support.sh saddles
bash replay-link-s.sh /path/to/java /path/to/KnotJob.jar
```

### Hopf concordance checks {#replay-hopf}

The two-variable Fox comparisons and separate rational region-inertia checks regenerate the exact polynomials and colored signatures. The colored replay checks the ten signatures from their original oriented port labels. The finite computations use the marked inputs, with the off-root extension proved in Proposition 16.

```sh
bash replay-support.sh hopf
```

### Branched-cover surgery and genus {#replay-surgery}

The signed surgery computation regenerates the pairing and signature tests on 103 fixed marks and 14 known trefoil splits. It takes the link $s$ labels for the changed projections from recorded KnotJob results. It recomputes the marks and the obstruction conditions on their own diagrammatic and arithmetic merits. The genus replay also checks the two Fox cofactors, exact smoothing counts, and the move sequence on each marked diagram where needed.

```sh
bash replay-support.sh surgery
```

### Checkerboard surface cuts {#replay-arcs}

The one-passage replay independently enumerates the full menu. The two-passage replay checks all retained chords, covectors and reference differences, using a separate enumeration for the retained routes through at most 18 passages. The full command repeats the original compressed censuses and cut reconstruction as well. The original two-passage order-15 census and reconstruction took 494 and 219 seconds on the recorded host, and the two independent verification runs took 203 and 45 seconds. Exact Jones evaluations use $A=2,3$ modulo 1000003.

```sh
bash replay-support.sh arcs
bash replay-support.sh full-arcs
```

### Visible tangles, projected cores, and the displayed surface {#replay-conway}

The geometry replay reproduces the visible cut list by primal and dual searches, checks the rational-side certificates and computes both closure orders for the remaining sides. Independent projected-core traversals and Fox evaluations validate the residue restrictions and retained determinant-three diagrams. The checkerboard replay confirms the intersection functionals and Jones checks on the specified displayed surface. The full command additionally repeats the original tangle and surface enumerations.

```sh
bash replay-support.sh conway
bash replay-support.sh full-conway
```

### Jones and Khovanov calculations {#replay-khovanov}

The Jones state sum and the graded rank recurrence run on the bundled marked diagram and saved cone dimensions. The Khovanov replay regenerates the ordinary groups and dot cones, checks the dimensions and differentials with exact elimination, and runs an independently implemented full cube on the four actual reverse-band controls. The 25-crossing target is computed with KnotJob in more than one crossing order and marking, with an explicit regrading check. The Java replay took about 159 seconds on the recorded host. Eclipse ECJ 3.43.0 compiles the tangle driver. The guide records its SHA-256 digest and the runtime and library locations.

```sh
bash replay-support.sh khovanov
bash code/stage17_replay.sh
```

## Claim status and availability

The exact individual formula for arbitrary real-valued slice–torus invariants remains open on the separated benchmark in this work. The squeezing theorem proves the full real-valued conclusion on its defined domain. The five-strand theorem gives the stated average bound on the real-valued class and the individual zero under the extra integrality and reversal hypotheses. The normal-form reduction and the restricted-model obstruction retain their stated scopes. Corollary 7 proves that all real-valued slice–torus invariants take the value one on its seven-strand family.

Proposition 12 gives a necessary square-class test for the locally knotted torus-link comparison. It gives a modulo-eight exclusion, an upper bound on the number of admissible parameters passing the test, and exclusions on the stated roster of 23 marks. Whether the marked-cut family represents infinitely many distinct strong concordance classes after local knotting is unresolved in this edition.

The source bundle contains this manuscript, references, the reviewed baseline and the connected-sum source, Python code, the replay guide and SHA-256 manifests. The version lineage is the [Zenodo concept record](https://doi.org/10.5281/zenodo.24899990). Cite the published mirror theorem using its [first-edition DOI](https://doi.org/10.5281/zenodo.24899991).

## Acknowledgements and AI use

The authors of the cited results supplied the local ribbon move, the benchmark saddle, the underlying slice–torus bounds, the quasipositivity and squeezing criteria, and the knot computations credited above. OpenAI Codex (GPT-6, 6 December 2026) derived and drafted the arguments, wrote and ran the local code, and conducted separate mathematical reviews of the earlier results. OpenAI Codex (GPT-6, 7 December 2026) audited the route to the full conjecture, assembled version 2.0, reviewed the supporting arguments, checked the scope of Proposition 12 and reran selected finite computations. The diagram and algebra replays are distinct from the written smooth-topology arguments. Tomás Correia is the author of the edition and takes responsibility for the content as published.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The bundled Python code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).


## References {#references}

See the accompanying [bibliography](references.bib).
