# An odd-characteristic seed criterion for generalized Conway knots

Private research manuscript, version 0.1, 5 December 2026 UTC. Task `RDIR-slice-ribbon-targeted-8-stage-cb256ac0e6`, research base `f109854`. OpenAI Codex (GPT-6) developed the argument, adapted the computation, ran the checks and wrote the manuscript. This is a computer-assisted partial result on Golla–Pinzón-Caicedo's Conjecture 1.4. Independent mathematical review, human expert checking and Lean formalization remain pending.

## 1. Statements

Let $C_{r,n}$ be the generalized Conway knot in the left panel of Golla and Pinzón-Caicedo's Figure 2. Use reduced ordinary Khovanov homology $V_p(K)$ over $\mathbb F_p$, with Sano's quantum convention, the based quotient by the marked dot, and the reduced unknot in grading $(0,0)$. Write $E=\mathsf e$ and $\delta=q+2h$.

**Theorem 1.** Let $r\ge2$ and let $p$ be any odd prime. On the negative twist ray $n<0$, the dimensions of the targets and ranks of

$$
E:V_p^{2,-4}\longrightarrow V_p^{0,0},\qquad
E^2:V_p^{3,-6}\longrightarrow V_p^{-1,2}
$$

are independent of $n$. If both maps are onto at $n=-1$ for some odd prime $p$, then $C_{r,n}$ has infinite order in smooth knot concordance for every nonzero integer $n$. The choice of prime can depend on $r$.

**Theorem 2.** For every integer $3\le r\le14$ and every integer $n\ne0$, $C_{r,n}$ has infinite order in smooth knot concordance. Every positive connected-sum multiple therefore fails to bound a smooth disk in $B^4$.

**Proposition 3.** For $r=8$ and every $n<0$, the mod-three ranks and target dimensions in Theorem 1 are $(12,12)$ and $(3,4)$. On the same seed over $\mathbb F_5$ they are $(12,12)$ and $(4,4)$. At $r=14$ the corresponding pairs are $(21,21)$ and $(6,7)$ over $\mathbb F_3$, and $(21,21)$ and $(7,7)$ over $\mathbb F_5$. In particular the mod-three surjectivity hypothesis fails at two values of $r$ in the nontrivial range of the conjecture. At $r=8$, on the negative twist ray, a reduced unknot $\mathbb F_3[E]$-summand occurs in the homology of the $m$-fold connected sum exactly when the positive integer $m$ is even.

The original conjecture asks for infinite order in the nonzero parameter range. Its diagram has known unknot exceptions $r\in\{-2,-1,0,1\}$ or $n=0$, a symmetry $r\mapsto-r-1$, and the mirror relation in $n$. The nontrivial range up to the parameter symmetry is $r\ge2,n\ne0$. Golla–Pinzón-Caicedo's Theorem 1.3 and Donatone et al.'s Remark 20 give independent proofs at $r=2$. Sano's Theorem 3 gives individual-copy non-sliceness for three absolute twists at $r=3$ and one at $r=4$. The previous consolidation covers the order result through $r=6$. The full nontrivial conjecture still requires a uniform argument for the remaining $r$. [Golla–Pinzón-Caicedo, Figure 2, Theorem 1.3 and Conjecture 1.4](https://arxiv.org/html/2609.22378v1#S1.SS1) · [Parameter symmetries and exceptions, Boehnke et al., §3 and (9)](https://arxiv.org/html/2009.00522#S3) · [Donatone et al., Remark 20](https://arxiv.org/html/2606.30422v2#S3) · [Sano, Theorem 3](https://arxiv.org/html/2612.02249v1#S1) · [Stage 7 version 2.0](https://doi.org/10.5281/zenodo.24860291)

## 2. From the two-column complex to the seed ranks

The ordinary diagonal support proof in Stage 6 §3 uses a split saddle that sends each specified basis vector to a diagonal-two vector with unit coefficient, and then uses mirror duality. It applies over every field. The triangular pivots in Stage 7 Proposition 1 have coefficients $\pm1$, so the horizontal-column vanishing for $h<-1$ on $\delta=0$ also applies over every field. The columns in the upper turnback complex are shifts by $(j,-2j)$ of that horizontal complex. Its terminal through column has the shifted homology of $C_{r,0}=U$. In particular $V_p$ is supported on $\delta=-2,0$, with $h\ge-1$ on $\delta=0$. The tail $F^2$ of upper degrees at least two has no homology on diagonal two, and on diagonal zero it has $h\ge1$. [Support proof](STAGE-6-PROOF.md#3-support-for-every-lower-box-parameter) · [Triangular pivots](STAGE-7-UNIFORM.md#2-uniform-lower-bound-on-the-horizontal-column)

The Stage 7 transfer of the action uses anticommutation of the signed reverse saddles, cancellation of the two opposite upper traversals, and Gaussian elimination at unit entries. The mixed term lowers upper degree by at most one. Its only possible entry leaving $F^2$ is the upper reverse sum from column two to column one. In the two-crossing model the two reverse entries from $II$ agree in coefficient and their common saddle times the diagonal pair is killed by projection $(u,v)\mapsto v-u$. Prepending crossings preserves that zero by the row-preserving retraction, and two insertions preserve the low-column entries. These equations use integral coefficients, including the factor $2$ of the mixed term, and so they apply over $\mathbb F_p$. Thus the action descends to an identical two-column quotient for every negative twist. At fixed quantum grading, the long exact sequence for $F^2$ makes the map to quotient homology onto in every bidegree on diagonal zero, because the next term is on diagonal two. It is an isomorphism at $h=-1$ and $h=0$. Therefore all maps considered here ending at those two target bidegrees have the same ranks as in the two-column quotient. This also applies to $E:V_p^{1,-2}\to V_p^{-1,2}$. [Stage 7 transfer and exact sequence](STAGE-7-UNIFORM.md#3-the-common-two-column-action) · [Stage 7 independent review](REDTEAM-7.md) · [Sano, §4.7](https://arxiv.org/html/2612.02249v1#S4.SS7)

## 3. Why an odd prime suffices

**Lemma 4 (graded tensor blocks).** Over a field of characteristic $p$, let $J_l$ and $J_m$ be graded interval modules for an operator $z$ of degree one, of lengths $1\le l,m\le p$. Give the tensor product the operator $z=x+y$. Every output interval of length below $p$ has center equal to the sum of input centers. An interval with a factor of length $p$ gives only length-$p$ output intervals.

**Proof.** By shifting the input gradings, take both generators in degree zero. The module is $k[x,y]/(x^l,y^m)$ with $z=x+y$. If $l=p$, the substitution $x=z-y$ identifies it with $k[z,y]/(z^p,y^m)$, graded free over $k[z]/(z^p)$, and the symmetric case follows.

A factor of length one only shifts the other interval. Assume now $2\le l\le m<p$. When $l+m\le p+1$, multiplication by $x+y$ is strong Lefschetz on this graded complete intersection, by Iarrobino, Macias Marques and McDaniel, Lemma 2.12 and its application to $R(m,n)$ in §2.2 before Lemma 2.14. One may extend scalars to an infinite field for the generic linear form and scale its two nonzero coefficients; the rank identities then descend to the original field. The socle degree is $s=l+m-2$ and $p\ge s+1$. Here is how the Lefschetz isomorphisms give the center claim. For each degree $i\le s/2$, the map $z^{s-2i}$ from degree $i$ to $s-i$ is an isomorphism. In a homogeneous interval decomposition, every interval containing degree $i$ must also contain degree $s-i$, and conversely. This forces the two endpoints of any interval to sum to $s$. [Iarrobino–Macias Marques–McDaniel, Lemma 2.12 and §2.2](https://arxiv.org/pdf/1807.05869#page=12)

For $l+m>p+1$, put $A=k[z]/(z^p)$. Write $J_b(u)$ for a block with generator in degree $u$. Tensor the exact sequence

$$
0\longrightarrow J_{p-m}(m)\longrightarrow J_p(0)\longrightarrow J_m(0)\longrightarrow0
$$

with $J_l(0)$ under the sum action. The middle term is graded free. The first term $L$ is a tensor product in the previous case, since $l+p-m\le p$. Its intervals have length below $p$ and common center $(p+m+l-2)/2$. For the last term $M$, take the graded free presentation obtained by taking a free generator in the bottom degree of every interval of $M$. A nonfree interval $J_b(u)$ has kernel interval $J_{p-b}(u+b)$ in this presentation. The center increases by $p/2$. The two presentation kernels are stably isomorphic by graded Schanuel's lemma, which follows by comparing their pullback and splitting each projection onto a graded free module. Homogeneous interval decompositions have unique multiplicities, as ranks between degrees recover them by inclusion and exclusion. Consequently every nonfree interval of $M$ has center $(p+m+l-2)/2-p/2=(l+m-2)/2$. Shifts restore arbitrary input centers. $\square$

A change to increasing degree for $z$ corresponds in Khovanov grading to the substitution $h=h_0-2\deg z$ on each parity. The center identity therefore holds in the original homological grading, and diagonals add. Standard results on modular Jordan partitions describe related tensor products. The argument here records the grading and uses the primitive sum action. [Glasby–Praeger–Xia, modular Jordan partitions](https://arxiv.org/abs/1403.4685)

To apply the lemma, Sano's ordered product formula expresses $E$ as a sum of products of two odd signed reverse saddles. The pair products commute and each has square zero. The characteristic-$p$ binomial identity gives $E^p=0$ on the ordinary complex, hence on reduced homology. The based connected-sum complex reduces to the tensor product over the field at the marks. In the concatenation of the two complete knot traversals the cross term is the product of their signed reverse-saddle sums. Each sum is zero because the two visits to any crossing have opposite color signs. Thus the action on the tensor product is $E_K\otimes1+1\otimes E_J$. These are the characteristic-independent parts of the Stage 4 argument. [Sano, equations (4.10), (4.13), (4.16), Proposition 4.88 and Corollary 4.90](https://arxiv.org/html/2612.02249v1#S4) · [Dunfield–Lipshitz–Schütz, §2.2](https://arxiv.org/html/2312.09114#S2.SS2) · [Stage 4 proof](STAGE-4-PROOF.md#2-a-reduced-connected-sum-obstruction-in-characteristic-three)

By §2, on diagonal zero a block has bottom degree $b\ge-1$. A length-$l$ block has center $b+l-1$. Surjectivity of $E^2$ into degree $-1$ excludes blocks of lengths one and two meeting that degree. Surjectivity of $E$ into degree zero excludes singletons there. All blocks of length below $p$ on diagonal zero thus have strictly positive center. In a tensor product any diagonal-zero contribution needs diagonal zero from every factor, because all diagonals are nonpositive. By Lemma 4 this property of the short centers survives every positive tensor power. In particular there is no singleton in $(0,0)$. Sano's Theorem 5.42 for the ordinary Frobenius parameters $h=t=0$ supplies precisely that reduced summand for any smooth slice knot, with coefficients in the chosen field. It therefore obstructs every positive multiple on the negative ray. The diagram's mirror symmetry gives infinite order on the positive ray. This proves Theorem 1. [Sano, Theorem 5.42](https://arxiv.org/html/2612.02249v1#S5.SS6)

## 4. Exact calculations and scope

Each table entry is rank/target dimension at $n=-1$. At $r=8$ and $r=14$, the mod-three rank defect in the second map disappears in characteristic five.

| $r$ | Field used for order | $E$ | $E^2$ |
|---:|---:|---:|---:|
| 3 | $\mathbb F_3$ | 4/4 | 1/1 |
| 4 | $\mathbb F_3$ | 6/6 | 2/2 |
| 5 | $\mathbb F_3$ | 7/7 | 2/2 |
| 6 | $\mathbb F_3$ | 9/9 | 3/3 |
| 7 | $\mathbb F_3$ | 10/10 | 3/3 |
| 8 | $\mathbb F_5$ | 12/12 | 4/4 |
| 9 | $\mathbb F_3$ | 13/13 | 4/4 |
| 10 | $\mathbb F_3$ | 15/15 | 5/5 |
| 11 | $\mathbb F_3$ | 16/16 | 5/5 |
| 12 | $\mathbb F_3$ | 18/18 | 6/6 |
| 13 | $\mathbb F_3$ | 19/19 | 6/6 |
| 14 | $\mathbb F_5$ | 21/21 | 7/7 |

The two-column checks use the whole column spaces of the incoming and outgoing differentials, then compute $E$ and $E^2$ on the source cycles modulo target boundaries. In all successful seed cases the rank is attained using individual all-turnback generators as source cycles. In these generators the single unmarked circle is dotted. The certificate records each chosen generator by local degrees and dot mask, and the pivot coordinate and nonzero pivot value of its image after reduction. Reducing the successive images against the boundary space and the previous images proves independence in target homology. The product of the recorded pivot values is the echelon minor determinant. The saved rank and dimension equalities then prove Theorem 2 by Theorem 1. [Mod-three two-column data](data/stage8-f3.jsonl) · [Mod-five two-column data](data/stage8-f5.jsonl)

For the rank defect the certificate additionally provides a target cycle $v$, a target functional $\lambda$, and a functional $\mu$ on the next differential group of the $E^2$ source. The verifier checks $d v=0$, $\lambda(v)\ne0$, $\lambda d_{\mathrm{in}}=0$ and $\lambda E^2=\mu d_{\mathrm{source}}$ on every source column. This proves that $[v]$ lies outside the image. In coordinates $(a,r-b,r+1-c,d,j)$ for the four lower terms and the retained upper column, both mod-three defects have the same 14-term $\lambda$, the same one-term $\mu$, and the same cycle. This exact match suggests testing a local recurrence as the lower boxes grow by six crossings. At $r=8$, the full-complex run also gives rank four for $E:V_3^{1,-2}\to V_3^{-1,2}$. Thus the degree $-1$ target admits three length-three blocks and exactly one length-two block with center zero. Every other short block on diagonal zero has positive center, by the rank at degree zero and the lower bound on $h$. In characteristic three projective factors give projective products, and $J_2\otimes J_2$ with center-zero inputs consists of a length-three block and a centered singleton. Explicitly, the length-three block is generated by $1$ in $\mathbb F_3[x,y]/(x^2,y^2)$ and the singleton by $x-y$. Hence the sole possible center-zero nonprojective tensor contribution is a singleton for even $m$ and a length-two interval for odd $m$. That proves Proposition 3's last assertion. [Mod-three full seed](data/stage8-full-f3.jsonl) · [Defect certificate at $r=8$](data/stage8-f3-r8-defect.json) · [Defect certificate at $r=14$](data/stage8-f3-r14-defect.json)

The base computation uses the SRRT5 raw-box construction and the Stage 6 Figure 2 traversal, extending elimination over $\mathbb F_3$ to field inverses. Small local boxes are reduced from their raw binary cubes. Longer boxes use the credited SRRT3 incremental cobordism code. A second calculation uses incremental transfer from a separate Figure 2 walk and a different homology rank algorithm, assembling all degrees of the five-box seed at $r=8$ and the grades needed for the rank calculation at $r=14$. Both share the dotted Frobenius model and the incremental local implementation on long boxes. The second calculation checks $d^2=0$ and $dE=Ed$ and reproduces the relevant dimensions and ranks. The tensor checker evaluates binomial matrices and the ranks between every pair of homogeneous degrees for 206 unordered length pairs over $\mathbb F_3,\mathbb F_5,\mathbb F_7,\mathbb F_{11},\mathbb F_{13}$. These finite calculations supplement the written tensor lemma. [Full seed data at $r=8$](data/stage8-full-f5.jsonl) · [Independent selected grades at both mod-five seeds](data/stage8-window-f5.jsonl) · [Tensor checks](data/stage8-tensor.jsonl) · [Artifact manifest](data/stage8-sha256.txt)

All computations ran on Python 3.14.4 at `nice -n 10`. `data/stage8-run-times.txt` records the measured full seed and long-box checks. To replay from an active campaign, use its current first-window meter and deadline. Commands print deterministic receipts to standard output.

```bash
nice -n 10 sha256sum --check data/stage8-sha256.txt
nice -n 10 /usr/bin/python3 -I -B code/stage8_fields.py --field 3 \
  --start-meter "$meter" --deadline "$deadline" 3 4 5 6 7 8 9 10 11 12 13 14 | cmp - data/stage8-f3.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage8_fields.py --field 5 \
  --start-meter "$meter" --deadline "$deadline" 8 14 | cmp - data/stage8-f5.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage8_fields.py --field 3 --full \
  --start-meter "$meter" --deadline "$deadline" 8 | cmp - data/stage8-full-f3.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage8_fields.py --field 5 --full \
  --start-meter "$meter" --deadline "$deadline" 8 | cmp - data/stage8-full-f5.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage8_fields.py --field 5 --full --focus \
  --start-meter "$meter" --deadline "$deadline" 8 14 | cmp - data/stage8-window-f5.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage8_defect.py --r 8 \
  --verify data/stage8-f3-r8-defect.json --start-meter "$meter" --deadline "$deadline" | cmp - data/stage8-f3-r8-defect.json
nice -n 10 /usr/bin/python3 -I -B code/stage8_defect.py --r 14 \
  --verify data/stage8-f3-r14-defect.json --start-meter "$meter" --deadline "$deadline" | cmp - data/stage8-f3-r14-defect.json
nice -n 10 /usr/bin/python3 -I -B code/stage8_tensor.py | cmp - data/stage8-tensor.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage8_verify.py | cmp - data/stage8-verification.json
```

At each fixed $r$, rational surjectivity would imply surjectivity over all but finitely many odd prime fields. The reduced complex and signed action are defined over the integers, and the differential and augmented ranks determining the two induced ranks are unchanged modulo primes avoiding their nonzero rank minors. This gives a precise rational target for a uniform lower-box argument.

The exact computations cover the stated finite lower-parameter range. The infinite twist ranges use the written transfer and tensor arguments. Searching the primary literature by both spellings of generalized Conway, the conjecture and author names, the $r=8,14$ parameter labels and Sano's action found no earlier proof in the checked sources of the added order range or the odd-characteristic criterion for this family. The tensor algebra uses known Lefschetz theory. This manuscript and its code are private campaign artifacts. It has no DOI and awaits independent mathematical review. [Stage 7 precedence](PUBLISH-7.md) · [Conjecture and diagram](https://arxiv.org/html/2609.22378v1#S1.SS1)
