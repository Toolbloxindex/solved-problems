# A one-seed reduction for the generalized Conway concordance-order problem

Private research manuscript, version 0.1, 5 December 2026 UTC. Task `RDIR-slice-ribbon-targeted-7-stage-a1c3026e13`. OpenAI Codex (GPT-6) developed the reductions, wrote the replay and prepared this manuscript, starting from research commit `63b6296`. The infinite-parameter arguments are written mathematics awaiting independent review. The computations check examples and the local identities. Human expert verification and Lean formalization remain pending.

## 1. Statements

Let $C_{r,n}$ be Golla and Pinzón-Caicedo's Figure 2 left diagram. For $r\ge2$ and $n<0$, write $V_{r,n}=\widetilde{\mathrm{Kh}}(C_{r,n};\mathbb F_3)$ in Sano's quantum convention with the reduced unknot in grading $(0,0)$. Write $E=\mathsf e$, of bidegree $(-2,4)$, and $\delta=q+2h$. Denote by $C_H(r)$ the reduced horizontal-smoothing column, with the normalization in Stage 6 §3.

**Proposition 1.** For every integer $r\ge2$, the diagonal-zero part of $H(C_H(r))$ vanishes for $h<-1$. Consequently the same vanishing holds for $V_{r,n}$ for every $n<0$.

**Theorem 2.** Fix any integer $r\ge2$. The dimensions of the two targets and the ranks of the two maps

$$
E:V_{r,n}^{2,-4}\longrightarrow V_{r,n}^{0,0},\qquad
E^2:V_{r,n}^{3,-6}\longrightarrow V_{r,n}^{-1,2}
$$

are independent of $n<0$. If both maps for $n=-1$ are surjective, every $C_{r,n}$ with $n\ne0$ has infinite smooth concordance order. Thus proving these two rank statements on $C_{r,-1}$ for every $r\ge3$ suffices for the nontrivial range of Conjecture 1.4 beyond the established $r=2$ branch.

The original preprint phrases its conjecture for nonzero $r,n$. Its Figure 2 family has known unknot exceptions $r\in\{-2,-1,0,1\}$ or $n=0$, the symmetry $r\mapsto-r-1$, and the mirror relation in $n$. The nontrivial range up to the parameter symmetry is $r\ge2,n\ne0$. [Golla–Pinzón-Caicedo, Theorem 1.3, Conjecture 1.4 and Figure 2](https://arxiv.org/html/2609.22378v1#S1.SS1) · [Boehnke et al., §3 and equation (9)](https://arxiv.org/html/2009.00522#S3) · [Donatone et al., Remark 20](https://arxiv.org/html/2606.30422v2#S3)

## 2. Uniform lower bound on the horizontal column

Use the lower boxes $A,B,C,D$ of signed lengths $(r+1,-r,-r-1,r)$. Give the positive boxes $A,D$ local degrees $a,d$, respectively, with through matching $I$ in degree zero and horizontal matching $U$ in degrees $1,\ldots,r+1$ and $1,\ldots,r$, respectively. Give $B,C$ local degrees $b,c$, with $I$ in their last degrees $r,r+1$, respectively, and $U$ otherwise. For an upper horizontal closure these matchings form two circles when all four are $U$, and otherwise form one circle for each through matching. The mark is on an exterior arc. On an all-$U$ state the top and bottom halves of every lower box lie on the two different circles. The internal arrows between consecutive $U$ terms are sums or differences of a dot on each of those two halves, each with a unit coefficient. The saddle at an endpoint changes one matching. These descriptions follow from the dotted two-strand contraction. [Stage 6 §3 and independent review](STAGE-6-PROOF.md#3-support-for-every-lower-box-parameter) · [Bar–Natan, Lemmas 4.1–4.2](https://arxiv.org/pdf/math/0606318v1#page=4)

For fixed $h\le-2$, put $t=h+2r+1$ and take $q=-2h$. Use $p$ for the number of positive through boxes and $m$ for the number of negative through boxes. The case $m=2$ is impossible in total degree $t\le 2r-1$. The quantum shift formula in Stage 6 gives precisely the following diagonal-zero target states.

- When $p=0$, there is one basis vector at each $(a,b,c,d)$ satisfying $a,d\ge1$ and $a+b+c+d=t$. For $m=0$ the free circle is dotted. For $m=1$ the sole circle is marked and carries the unit.
- When $p\ge1$, there are target states only at $m=1$, and all unmarked circles are dotted.

The following proof puts every such vector in the image from $(h-1,q)$, which gives the vanishing. First treat $p=0$, and put $x=r-b$, $y=r+1-c$. Then $x+y=a+d-h\ge a+d+2$. Order these target vectors by the pair $(W,-a-d)$ in increasing lexicographic order, where

$$
W=\frac{a(a+1)+d(d+1)}2+\sum_{j=1}^{b}(r-j)+\sum_{j=1}^{c}(r+1-j).
$$

Ties that remain after the two coordinates can be ordered arbitrarily. The marginal costs of the four possible arrows to a target are $a,x,y,d$ in box order. Let $u=\min(a,d)$.

- If $x,y\ge u+1$ and $u=1$, take the source with the smaller positive degree replaced by its through term. Neither negative box can cross an endpoint since $x,y\ge2$. The source is on the sole marked circle, so all internal dotted arrows vanish in the quotient. Changing the positive through term to $U$ splits the circle. Exactly one term of $\Delta(1)$ survives and dots the new unmarked circle. This produces the target by itself, up to sign.
- If $x,y\ge u+1$ and $u\ge2$, decrement that smaller positive degree. The source is the all-$U$ state with no dots. The arrow to the target has marginal cost $u$. The other positive arrow costs at least $u+1$. The negative arrows cost $x-1$ and $y-1$, each at least $u$. If one ties, it has smaller $a+d$ at the output, and is later in the displayed order.
- If $\min(x,y)\le u$, choose the negative box attaining this minimum $z$. Its degree is at least one because otherwise $u\ge r$ and $t\ge a+d\ge2r$. The other deficit is at least $u+2$ since $x+y\ge a+d+2$. Decrement the chosen negative degree to obtain an all-$U$ undotted source. Its arrow to the target costs $z$, while the other negative arrow costs at least $u+1$ and either positive arrow at least $u+1$. If the target is at the negative through endpoint, the arrow merges two undotted circles and sends $1\otimes1$ to $1$ with unit coefficient.

In the two cases with competing outputs the desired target is the **first** possible output in this ordering. Process the order **from the last vector to the first**. Each competitor, which is later, already lies in the image. This proves that every $p=0$ target lies in the image. All arrows within an all-$U$ source that retain that matching act by a unit times the dot on the unmarked circle. Missing arrows at the local endpoints have no effect on the ordering argument.

For a target with $p\ge1,m=1$, replace its one negative through box by the last $U$ term and dot every unmarked circle. Every internal dot arrow vanishes. The other negative box cannot be at its last $U$ term, since then the target degree would be $h=a+d-1\ge-1$. The negative endpoint that restores the target splits a circle and takes this generator to the all-dotted target with unit coefficient, whether or not the split circle contains the mark. A possible positive endpoint has $m=0$ and $p$ decreased by one. It can contribute on diagonal zero only when $p$ decreases to zero, in which case that output has already been proved a boundary. This finishes the proof for all $r\ge2$. All signs used here are units and the argument works over the integers for this vanishing.

In the normalized $k=2|n|$-crossing upper complex, the turnback columns have the homology of $C_H(r)$ shifted by $(j,-2j)$ for $0\le j<k$. The terminal column has unknot homology shifted by $(k,-2k)$, since $C_{r,0}=U$. Stage 6 Proposition 2 bounds all columns on $\delta=-2,0$. The finite upper filtration passes this bound and the diagonal-zero lower bounds to the full homology and to each tail $F^L$ of columns $j\ge L$. For $F^2$ in particular there is no diagonal-zero homology below degree one. [Stage 6 §§3–4](STAGE-6-PROOF.md#3-support-for-every-lower-box-parameter) · [Donatone et al., Remark 20](https://arxiv.org/html/2606.30422v2#S3)

## 3. The common two-column action

Base the knot at the exterior edge entering the first upper pass. On the negative ray this pass runs down through all $k$ upper crossings and the other pass runs up in reverse order. Factor the based walk as $T_\downarrow,W,T_\uparrow,W'$. The signed reverse-saddle word for $T_\downarrow$ consists of $A_1,\ldots,A_k$. The second upper word is $-A_k,\ldots,-A_1$. Here opposite signs for the two visits follow from the alternating incoming-color signs on a complete based knot traversal. Set $\Xi_k=\sum A_i$ and $L=\sum_{W}\eta_j$. The sum on $W'$ is $-L$. This follows because every reverse saddle occurs twice with opposite signs in the complete word and the two upper words cancel. Use the same convention as Sano for the ordered product $\sum_{i<j}\eta_i\eta_j$, where the rightmost map acts first. [Sano, Definition 4.16, Proposition 4.88 and Corollary 4.90](https://arxiv.org/html/2612.02249v1#S4)

The terms with two upper saddles vanish. The contributions internal to the two upper words cancel by reversing their order and using anticommutation. The term between those words is $-\Xi_k^2=0$. The four upper–outside blocks contribute

$$
\Xi_k L+\Xi_k(-L)+L(-\Xi_k)+(-\Xi_k)(-L)=2\Xi_k L.
$$

Thus the remaining action comprises terms with no upper saddle and a mixed term with just one upper saddle. An insertion of two crossings leaves all old relative positions and old signs unchanged. Here and below a contraction in the upper box is glued to the unchanged exterior and respects upper local homological degree. Exterior saddles keep that degree fixed. The Koszul sign on an exterior saddle depends only on the degree of the upper input, so it factors out of the upper contraction. In particular the mixed term can lower upper degree by at most one, and its upper part is the transfer of $\Xi_k$ itself.

**The entry of $\Xi_k$ from column 2 to column 1 vanishes for all even $k\ge2$.** At $k=2$ use cube order new top crossing, old bottom crossing. The degree-one terms are $u=IU$ and $v=UI$, and degree two is $II$. Deloop the circle in $UU$. Each arrow from its undotted coordinate to a degree-one term is the identity with the same sign. Cancel that coordinate against $u$, so the projection on degree one is $(u,v)\mapsto v-u$. From $II$, reversing the top crossing goes to $v$ and reversing the bottom crossing goes to $u$ by the same saddle after identifying the straight strands. The two traversal weights are opposite, and the bottom reverse also has cube sign $-1$ from the top bit. The two coefficients therefore agree, and the projection kills their sum. Changing the common starting-color sign does not change the conclusion.

For the extension step prepend one upper crossing and use the two-row contraction of Stage 2. The retained inclusion in every nonterminal column is in the new zero row. The projection on inputs in that row is unchanged by the row-preserving perturbation because the vertical contracting homotopy is zero there. This includes the new penultimate term built from the old terminal $I$ input. A reverse saddle at the new crossing kills such an inclusion. An old single reverse saddle retains the zero bit and can be projected through the old contraction first, followed by the new row contraction. On surviving entries the old signed sum has at most a common sign change from the extra first-pass visit. Therefore a zero transferred old entry from degree two to degree one remains zero after the extension. The same row argument applies to two successive insertions for all old turnback-to-turnback entries. Both substitutions on the old upper dot cancel, as do the signs from the two new visits. [Stage 2, local two-row contraction and operator transfer](STAGE-2-PROOF.md#transferring-the-operator) · [Independent review of that contraction](redteam-v2/REDTEAM.md#1-the-step-from-the-seeds-to-all-twists)

It follows that $E$ preserves $F^2$. The only entry that could leave the tail is the mixed term from column two to one, and it vanishes by the preceding calculation. The quotient $Q_r=C(C_{r,-|n|})/F^2$ consists of columns zero and one with an induced $E$. The ordinary differential and all entries of the transferred action within these two columns agree for every even $k\ge2$ by the two-crossing transfer. Terms without upper saddles act on each upper column through the identity of that local matching. Terms with one upper saddle use the single-saddle transfer just checked. This identifies the quotient complexes with their induced operators, including the quotient square. The quotient map from full reduced homology to $H(Q_r)$ is surjective in every bidegree on diagonal zero, since the next cohomological degree at fixed quantum degree lies on diagonal two, which is absent in $H(F^2)$. In degrees $h=-1$ and $h=0$ on diagonal zero the quotient map is also injective, since $F^2$ has no diagonal-zero homology there by Proposition 1. Commuting the quotient map with $E$ and $E^2$ proves Theorem 2's rank and target-dimension claim. The two-column differential itself is the map $b-a$ between $U$ terms, where $a,b$ here denote the two boundary-dot endomorphisms of the upper matching. This follows by applying the old merge to the kernel inclusion $t\mapsto(-at,t)$ in the two-crossing calculation.

## 4. Infinite concordance order and the remaining rank problem

The Stage 4 tensor obstruction is independent of $r$ and $n$. In characteristic three $E^3=0$, and the reduced connected-sum action is primitive, so it acts on tensor products by $E\otimes1+1\otimes E$. A length-three Jordan block tensored with any block is free over $\mathbb F_3[E]/(E^3)$. Two length-two blocks yield a length-three block and a singleton whose center is the sum of input centers. A center is the midpoint of the homological degrees of the block. When all support diagonals are nonpositive and every length-one or length-two block on diagonal zero has positive center, these properties persist in every positive tensor power. This excludes the degree-$(0,0)$ unknot summand required by Sano's Theorem 5.42 for a smooth slice disk. [Stage 4 §2 and independent review](STAGE-4-PROOF.md#2-a-reduced-connected-sum-obstruction-in-characteristic-three) · [Sano, Theorem 5.42](https://arxiv.org/html/2612.02249v1#S5.SS6)

Proposition 1 removes the diagonal-zero degrees below $-1$. Surjectivity of $E^2$ onto degree $-1$ excludes any short block that meets that degree. Surjectivity of $E$ onto degree zero excludes a singleton there. All other short blocks on that diagonal have positive centers. The mirror relation extends the smooth order conclusion from the negative ray to the positive ray. This is the second assertion of Theorem 2.

The uniform open step for this method is the surjectivity of the displayed maps on $H(Q_r)$ for every $r\ge3$. The target side occupies just the first two upper columns even at the smallest nonzero twist. This leaves an explicit lower-box rank problem in four fixed bidegrees. Computations at individual $r$ and the ordinary Khovanov support argument alone leave the uniform action ranks undetermined.

## 5. Consolidated range and verification

**Corollary 3.** For every integer $3\le r\le6$ and every integer $n\ne0$, $C_{r,n}$ has infinite order in the smooth knot concordance group. In particular every positive connected-sum multiple of each knot fails to bound a smooth disk in $B^4$.

The first three rows below are backed by the independently reviewed Stage 4–6 certificates. The fourth row uses the seed calculation in this stage. In each pair the first entry is the rank and the second is the target dimension. Theorem 2 passes the seed result to all twists of both signs.

| $r$ | $E$ at $n=-1$ | $E^2$ at $n=-1$ | Certificate |
|---:|---:|---:|---|
| 3 | (4, 4) | (1, 1) | [Stage 4](data/stage4-verification.json), [review](REDTEAM-4.md) |
| 4 | (6, 6) | (2, 2) | [Stage 5](data/stage5-verification.json), [review](REDTEAM-5.md) |
| 5 | (7, 7) | (2, 2) | [Stage 6](data/stage6-verification.json), [review](REDTEAM-6.md) |
| 6 | (9, 9) | (3, 3) | [Five-box calculation](data/stage7-r6-tangle.jsonl), [raw-box and quotient certificates](data/stage7-r6-quotient.jsonl) |

For $r=6$, the five-box calculation and the separate raw-box reduction agree on every bigraded dimension and both induced ranks at $n=-1,-2,-3,-4$. The raw route independently reproduces the graded dual for $n=+1,+3$, checks $d^2=0$, $dE=Ed$ and induced $E^3=0$, verifies $E(F^2)\subseteq F^2$ on the complete negative inputs, and checks both ranks again after quotienting by $F^2$. The numerical routes have distinct reductions and share the Figure 2 and ordinary dotted Frobenius model. At $n=-1$ the quotient certificates provide nine and three source cycles respectively whose images are independent modulo boundaries. The selected echelon minors have determinants $2$ and $1$ modulo three. The $r=6$ horizontal-column calculation gives 177 classes on each diagonal and minimum $h=-1$ at $\delta=0$, matching the earlier Stage 6 diagnostic. The independent graph checker rereads the incoming saddle columns and verifies 32,109 triangular pivots across $2\le r\le12$. The upper reverse-saddle replay checks $k=2,4,6,8$, where each nonzero transferred first-pass entry is $2$ times the identity in this implementation, from odd $j$ to $j-1$. [Graph certificate](data/stage7-horizontal-pivots.jsonl) · [Local reverse-saddle replay](data/stage7-geometry.json) · [Earlier column data](data/stage6-columns.jsonl)

The five-box pass used 33.20 CPU seconds and 63,576 KiB peak RSS. The full raw-box and quotient pass used 83.32 CPU seconds and 108,292 KiB peak RSS. Python 3.14.4 ran both at `nice -n 10`. Recorded artifacts and replay scripts are private campaign files. The archive-ready checksum manifest records their exact bytes. There is no Stage 7 DOI or released code. [Five-box timings](data/stage7-r6-tangle.time) · [Raw-box timings](data/stage7-r6-quotient.time) · [Manifest](data/stage7-sha256.txt)

Replay in an active campaign using its current deadline and entry meter. The raw route credits the SRRT3/SRRT5 surface and local cube code and the Stage 6 independent raw driver. The independent graph route credits the Stage 6 boundary checker. The integer bracket route credits the Stage 6 bracket replay.

```bash
nice -n 10 sha256sum --check data/stage7-sha256.txt
nice -n 10 /usr/bin/python3 -I -B code/stage7_horizontal.py --start-meter "$meter" \
  --deadline "$deadline" 2 3 4 5 6 7 8 9 10 11 12 | cmp - data/stage7-horizontal-pivots.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage7_replay.py --start-meter "$meter" \
  --deadline "$deadline" --geometry | cmp - data/stage7-geometry.json
nice -n 10 /usr/bin/python3 -I -B code/stage5_tangle.py --r 6 --start-meter "$meter" \
  --deadline "$deadline" -1 -2 -3 -4 | cmp - data/stage7-r6-tangle.jsonl
nice -n 10 /usr/bin/python3 -I -B code/stage7_replay.py --start-meter "$meter" \
  --deadline "$deadline" | cmp - data/stage7-r6-quotient.jsonl
```

## 6. Jones breadth and the census boundary

For $s=|n|\ge1$, the Jones breadth of $C_{r,n}$ is $4r+2s$. Use the Kauffman bracket with an extra loop factor $D=-A^2-A^{-2}$ for every circle. Write $H_r$ for the bracket with the upper horizontal matching and $I_r$ for the bracket with the upper through matching. The latter is $D$ because $C_{r,0}$ is the unknot and the lower writhe is zero. In the lower diagram for $H_r$, the two monochromatic states each have $2r+1$ circles. Each includes two stacks of horizontal resolutions yielding $2r-1$ internal circles and two exterior circles. Replacing just one horizontal resolution in one of those stacks reduces the number of internal circles by one, since each length is at least two. Replacing just one vertical resolution in either of the other boxes merges two exterior circles. Therefore both monochromatic states are adequate, each giving the unique extremal bracket term. With $4r+2$ crossings, the endpoints of $H_r$ are $-8r-4$ and $8r+4$.

On the two Temperley–Lieb channels the negative full twist has eigenvalues $A^{-2}$ and $A^6$. Call the bracket with $2s$ negative upper half-twists $B_{r,s}$. The projector to the turnback channel is $U/D$, giving

$$
B_{r,s}=A^{-2s}D+(A^{6s}-A^{-2s})H_r/D.
$$

Thus the extreme exponents are $-8r-2-2s$ and $8r+2+6s$. Normalizing away the extra circle factor subtracts four from the breadth, and changing to the Jones variable divides by four. Mirroring preserves breadth. The elementary crossing bound on breadth excludes every $C_{r,n}$ with $r\ge5,n\ne0$ from the through-19 census, and distinguishes different absolute twists at fixed $r$ up to mirror. The independent integer replay verifies the identity and the endpoints at $2\le r\le8$ and $s\in\{1,2,3,4,7\}$. [Integer checks](data/stage7-geometry.json) · [Stage 3 proof of the crossing bound](STAGE-3-PROOF.md#4-distinctness-and-census-exclusion)

## 7. Precedence and scope

The primary preprints give two infinite-order proofs for $r=2$, and Sano's Theorem 3 gives several individual-copy obstructions for $r=3,4$. The campaign's separately reviewed versions establish the $r=3,4,5$ infinite-order branches. Searches by both spellings of generalized Conway, the authors, the concordance-order conjecture number, $C_{6,1}$, $C_{6,n}$ and the $\mathsf e$ operator found no earlier proof in the checked sources of the $r=6$ order statement or the uniform rank comparison above. Lobb's two-strand comparison concerns ordinary Khovanov–Rozansky calculations. It does not identify this operator on a two-column quotient. Theorem 2 reduces the full question to a single seed for each $r$. The uniform seed surjectivity for $r\ge7$ remains open in this manuscript. This work was carried out by OpenAI Codex (GPT-6) with exact computation and written proofs. Independent review of the new written arguments, human expert checking and Lean formalization remain pending. [Golla–Pinzón-Caicedo v1](https://arxiv.org/abs/2609.22378v1) · [Donatone et al. v2](https://arxiv.org/abs/2606.30422v2) · [Sano v1](https://arxiv.org/abs/2612.02249v1) · [Lobb](https://arxiv.org/abs/1103.1412v3) · [Fixed $r=3$ release](https://doi.org/10.5281/zenodo.24856509) · [Fixed $r=4$ release](https://doi.org/10.5281/zenodo.24857849) · [Fixed $r=5$ release receipt](PUBLISH-6.md)
