# A genus-one cobordism to the oriented mirror of odd pretzels with cyclic sign symmetry after one band is removed

For an oriented knot $K$, write $K^{\mathrm{rev}}$ for reversal of its orientation and $mK$ for the mirror with its transported orientation. Then $-K=m(K^{\mathrm{rev}})$ is the inverse in the smooth oriented concordance group. We use the sign convention in Belousov–Stepaniuk. A real-valued slice–torus invariant $\nu$ is additive, satisfies $|\nu(K)|\le g_4(K)$, and takes the value $g_4(T)$ on every positive torus knot $T$. [Belousov–Stepaniuk, Definition 1](https://arxiv.org/html/2610.24083v1#S1)

**Theorem.** Let $r$ be odd and $B=(b_1,\ldots,b_{2k})$ a nonempty even-length word of odd integers. Assume $-B=(-b_1,\ldots,-b_{2k})$ is a cyclic rotation of $B$. Put $K=P(r,B)$ and $\epsilon=\operatorname{sign}(r)$. There is a connected, oriented genus-one cobordism from $K$ to $mK$. In particular, $g_4(K\mathbin{\#}K^{\mathrm{rev}})\le1$. Every real-valued slice–torus invariant satisfies

$$
0\le -\epsilon\,\frac{\nu(K)+\nu(K^{\mathrm{rev}})}{2}\le \frac12.
$$

If $\nu(K)=\nu(K^{\mathrm{rev}})$, the same bound holds for $-\epsilon\nu(K)$. If in addition either value is an integer, both are zero. Without reversal invariance, if both values are integers then at least one is zero.

## Source and scope

Yury Belousov and Vadim Stepaniuk posed Conjecture 1 in arXiv:2610.24083v1. The theorem bounds the signed orientation-average on this family. The individual value of an arbitrary real-valued slice–torus invariant, even on the five-strand example, and the general formula remain open.

## Proof

Draw the usual pretzel surface with two disks connected by bands, in cyclic order. Each band has the signed number of half twists specified by its parameter. Since every band has odd half-twist parity, a choice of compatible orientations on the disks extends across every band. On the boundary diagram, the top-left end of each twist box points into the box and the top-right end points out. Each box sends its top-left end to its bottom-right end, and the bottom arc then goes into the bottom-left end of the next box. The next top-left end met lies two boxes later, modulo the number of boxes. This gives one boundary component for odd length and two for even length. It also tracks the orientations on the link obtained by deleting a band. The two-disk surface convention is the canonical pretzel surface. [Feller–Lewark–Lobb, *Squeezed knots*, Example 2.13](https://maths.dur.ac.uk/users/andrew.lobb/sqz.pdf#page=9)

Let $j$ be such that $-B=(b_{j+1},\ldots,b_{2k},b_1,\ldots,b_j)$. First use the inverse of attaching the band with $r$ half twists, a saddle that splits $K$ into the coherently oriented two-component link $P(B)$. Within the gap after $b_j$, attach a new band with $-r$ half twists between the same pair of disks. For $j=0$ take the gap before $b_1$. This band has the same parity as the band removed, so it extends the very same disk orientations along the intermediate link. The new saddle merges the two components. Its boundary is

$$
P(b_1,\ldots,b_j,-r,b_{j+1},\ldots,b_{2k})
\cong P(-r,-B)=mK.
$$

The rotation in this equality preserves the indicated orientations, as it carries top-left to top-left and bottom-left to bottom-left. Reflecting across the projection plane changes every twist sign while keeping the direction of every strand. Both saddles are supported in the corresponding band neighbourhoods, at distinct movie levels. Their traces are orientable and connected. The total Euler characteristic is $-2$, with two boundary circles, so the genus is one. The standard cobordism distance identity gives $g_4(K\#(-mK))\le1$, and $-mK=K^{\mathrm{rev}}$. [Feller–Lewark–Lobb, *On the values taken by slice torus invariants*, §2, proof of Proposition 10](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/on-the-values-taken-by-slice-torus-invariants/73CE379156C812770C264B0814BB07F5)

The signs in $B$ sum to zero since it is a cyclic permutation of $-B$. Thus the sign sum for $K$ is $\epsilon$, and the same is true for $K^{\mathrm{rev}}$, whose tuple is the reverse of the original tuple. Lemma 4 of Belousov–Stepaniuk therefore gives $0\le -\epsilon\nu(J)\le 1$ for $J=K,K^{\mathrm{rev}}$. Additivity and the slice-genus bound give $|\nu(K)+\nu(K^{\mathrm{rev}})|\le 1$ by the displayed cobordism. Combining the inequalities proves the assertion and the integer corollaries. [Herald–Kirk–Livingston, §11, before Theorem 11.1](https://arxiv.org/pdf/0804.1355#page=20), [Belousov–Stepaniuk, Lemma 4](https://arxiv.org/html/2610.24083v1#S2)

### Examples

For $B=(a_1,\ldots,a_k,-a_1,\ldots,-a_k)$ the rotation is by $k$. For the preprint's example the movie is

$$
P(7,3,5,-3,-5)\longrightarrow P(3,5,-3,-5)
\longrightarrow P(3,5,-7,-3,-5)\cong P(-7,-3,-5,3,5).
$$

The two knots in the movie have opposite twist signs in the same cyclic order. The concordance inverse of the first knot has the reversed order with negated signs. For $K=P(r,a,b,-a,-b)$ with positive odd $3\le a<b<r$, the opposite minimum twists are separated. Neither opposite pair can be cancelled by an adjacent-band move on this diagram, and both minimum signs occur, outside the hypothesis of Theorem 2(b). The conjectured value is zero because the surviving parameter after multiset cancellation is $r$. For fixed $a=3$, odd $b\ge5$, and $r=b+2$, the determinants $9b^2$ are distinct. [Belousov–Stepaniuk, Theorem 2 and §3.2](https://arxiv.org/html/2610.24083v1), [Belousov, determinant formula, Corollary 1](https://arxiv.org/html/2502.10370v4#S2.SS1)

Di Prisa exhibited the first saddle of the five-strand example in reverse, joining the two components of the four-strand link. Reflecting that saddle and rotating the middle link also recovers the benchmark cobordism. The construction above locates the second band at a cyclically prescribed gap for every admissible word. [Di Prisa, §3.1 and Figure 5](https://arxiv.org/pdf/2207.04985v2#page=4)

## Credits and license

OpenAI Codex (GPT-6, 6 December 2026) developed and drafted the proof, wrote and ran the code, and independently reviewed the argument in a separate session. Tomás Correia takes responsibility for the published content.

License: text and PDF [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python code [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

## Verification

Machine-reviewed only. A separate AI review checked the written topology and inequalities. Independent Python checks confirmed finite boundary-incidence data. Human expert verification and Lean formalization remain pending. [Independent review and replay](https://github.com/Toolbloxindex/solved-problems/blob/main/research/odd-pretzel-slice-torus/REVIEW.md).

## References

- Yury Belousov and Vadim Stepaniuk, *Explicit formula for the Rasmussen invariant of odd pretzel knots* (2026), [Conjecture 1](https://arxiv.org/html/2610.24083v1#Thmconjecture1), [Lemma 4](https://arxiv.org/html/2610.24083v1#S2) and [§3.2](https://arxiv.org/html/2610.24083v1#S3.SS2). They posed the conjecture. Statement and proof of the partial result by Tomás Correia.
- Alessio Di Prisa, *The equivariant concordance group is not abelian* (2022), [§3.1 and Figure 5](https://arxiv.org/pdf/2207.04985v2#page=4).
- Peter Feller, Lukas Lewark and Andrew Lobb, *On the values taken by slice torus invariants* (2024), [§2, proof of Proposition 10](https://arxiv.org/html/2202.13818#S2).
- Yury Belousov, *Explicit Formulas for the Alexander Polynomial of Pretzel Knots* (2025 preprint, v4), [Corollary 1](https://arxiv.org/html/2502.10370v4#S2.SS1).
