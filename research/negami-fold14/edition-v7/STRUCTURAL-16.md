# A tighter long-lift reduction for Negami's planar cover problem

5 December 2026 UTC · Internal proof draft

**Theorem.** Suppose a minimum-fold planar cover of $K_{1,2,2,2}$ has even fold $n\ge10$. In a cover normalized as in Annor–Nikolayevsky–Payne, there is an extraction from an inclusion-minimal long octahedral lift disk whose negative core fold $h$ and positive triangle count $t$ satisfy

$$h+t\le \left\lfloor\frac{3n}{4}\right\rfloor-1.$$

The cutoff improves by one at every $n\equiv2\pmod4$ in this range. At fold 26 the only score beyond Version 6's exact exclusions through 17 is 18. The theorem concerns the minimum score among all extractions and leaves the existence of a 26-fold planar cover open. [Annor–Nikolayevsky–Payne 2025, Lemmas 3–4 and 6](https://arxiv.org/html/2311.01672v2) · [Correia Version 6](https://doi.org/10.5281/zenodo.24854580)

## 1. Normalization and counts

Label the base by $0,\pm1,\pm2,\pm3$, with apex $0$. Use a connected minimum-fold cover having the normalization of ANP25 §4. Every base triangle is peripheral, since it is chordless and its deletion leaves a connected graph. Hence every short triangle lift is facial by Lemma 1. The normalization makes every long triangle lift nonfacial. A lift over a triangle is a disjoint union of cycles with lengths divisible by three. Call an octahedral vertex **good** if it belongs to exactly one long octahedral triangle lift, and **bad** if it belongs to more than one. Every octahedral vertex is in four octahedral lifts, one for each pair of adjacent directions in the square of its four octahedral neighbors. Its apex edge leaves at most three octahedral facial angles, so every such vertex belongs to at least one long lift. Let $\ell(v)$ be this number, $L=\sum_v\ell(v)$ the total long length, $\lambda=L/3$, and $E=L-6n=\sum_v(\ell(v)-1)$. The sums are over octahedral vertices. In particular $E$ is a multiple of three. [ANP25, Lemmas 1–3 and §7](https://arxiv.org/html/2311.01672v2#S7)

A minimal disk below is a closed disk bounded on the sphere by a long octahedral lift, with no different long octahedral lift in the closed disk. By ANP25 §4 and Lemma 4, each minimal disk contains an extraction lying strictly inside its boundary. Its score $s=h+t$ counts vertices of the extraction in each opposite label pair. We will also count all vertices of the ambient cover strictly inside a minimal disk, including those outside the chosen extraction. These two counts have different roles. [ANP25, §4 and Lemma 4](https://arxiv.org/html/2311.01672v2#S4)

## 2. Defects on a minimal boundary

**Lemma.** Let $C$ bound a minimal disk $D$ and have length $3k$, with $k\ge2$. The number $B$ of bad vertices on $C$ satisfies $3k\le4B-3$. If $B=3$, then $k=2$. For each of the three signed labels on $C$, at least one of its vertices has its apex neighbor in the open disk $D$.

**Proof.** Relabel so $C$ covers $(1,2,3)$. Each lift of $(-1,-2,-3)$ meeting the open disk lies entirely inside it, since it is disjoint from $C$. Each lift of $(1,2,3)$ meeting the open disk also lies entirely inside it, since two components lifting the same triangle have disjoint vertices. By minimality these lifts are short. There are thus $P$ vertices of each negative label and $U$ of each positive label strictly inside the disk. The apex count there is $P$, by the matching between apices and vertices of a fixed negative label, which cannot cross $C$.

Write $d=P-U$. For a fixed positive label $p$, its matching to the apex fiber gives exactly $d$ boundary vertices of label $p$ with an apex neighbor inside. Indeed, the $U$ interior positive vertices have their apex neighbors inside and the remaining interior apices must meet the boundary. The same count applies to the matching from $p$ to either of its negative neighbor labels. Consequently the boundary has $3d$ spokes to interior apices and $6d$ spokes to interior negative vertices. The long cycle has no chord since each of its vertices already has its two positive neighbors on the cycle. Its open disk contains a vertex by nonfaciality, and connectedness gives an edge from the boundary into the interior. One of the counted spokes must exist, so $d\ge1$.

At a good vertex on $C$, the three short octahedral faces occupy the three angles in a fan between the two $C$ edges. Its two negative neighbors are on that side and its apex neighbor is on the other side. Partition the good vertices into $I$ whose negative neighbors lie inside $D$ and $O$ whose negative neighbors lie outside. Adjacent good vertices must have their negative neighbors on the same side. Their common $C$ edge is in the long lift on one octahedral triangle type and in a unique short lift on the other type, so the latter gives the same facial side at both endpoints.

Two adjacent good vertices cannot both be inward. If they were, their common short face along the $C$ edge would have a negative third vertex $w$ inside $D$. The two good endpoints each give a short mixed triangle using $w$ and another negative vertex from their fans. These two triangles, the short face along the edge, and the short all-negative triangle at $w$ give four distinct short octahedral faces at $w$. The apex edge excludes that possibility. It follows that every inward good vertex has both neighbors bad.

Let $e$ count edges of $C$ between an outward good vertex and a bad vertex. Each such edge forces a different outward negative port at its bad endpoint, by the short face supplied by the good endpoint. The two edges of $C$ at a vertex correspond to its two different negative labels in these short triangles, so this counts ports without duplication. Counting the inward spokes yields

$$O\le 3d,\qquad 6d\le2(I+B)-e.$$

If $I$ and $O$ are positive, then $I\le B-1$. Each gap between consecutive inward good vertices has a bad vertex, and the gap containing an outward good vertex has two distinct bad vertices. Also $e\ge2$, because outward good vertices cannot have inward good neighbors. Thus $O\le I+B-1$ and $3k=I+O+B\le4B-3$. If $O=0$, then $I\le B$, so $3k\le2B\le4B-3$ using $3k\ge6$. If $I=0$ and $O>0$, then the spoke bounds imply $B>0$, so $e\ge2$ and $3k\le2B-1\le4B-3$. This proves $B\ge3$. At $B=3,k=3$, the first two inequalities force $I,O>0$, $I\le2$, $O\ge4$ and $e\ge2$. They would require $3d\ge4$ and $6d\le8$ for an integer $d$, which is impossible. Together with $3k\le9$, this proves the equality statement. $\square$

In particular $E\ge3$. If both disks bounded by a single cycle are minimal, every adjacent pair on that cycle contains a bad vertex. An adjacent good pair would have its short fan pointing into one of the two minimal disks, which the proof just excluded. Such a cycle of length $3k$ has at least $\lceil3k/2\rceil$ bad vertices.

## 3. Counting vertices in the leaf disks

For each of the four opposite triangle families $f$, let $\lambda_f$ be one third of the total length of its long lifts, including both signed triangle types. The lifts of one family are disjoint simple curves. When the family is nonempty, its complementary regions form a tree with one edge for each curve. Two leaf regions have disjoint open disks, and the closed disks each contain a minimal disk, allowing the entire closed leaf disk itself. Indeed, any different long-lift curve contained in a closed disk cuts off a proper subdisk on the side away from the disk's exterior. This also applies when that curve meets the original boundary. There are finitely many candidate disks. Choose one extraction in each of the two minimal disks. The two extractions are disjoint and off all family curves. If every extraction has score at least $s_0$, the same vertex count as in ANP25 gives

$$\lambda_f\le 2(n-s_0),\qquad 6n+3\le L\le24(n-s_0).$$

For a leaf whose closed disk is nonminimal, the bound for its family improves by at least two. To see this, choose a proper minimal subdisk, with boundary $C'$. No different curve from the leaf's family can be contained in that closed leaf disk, since it would be disjoint from the leaf boundary and split the open leaf region. So the base triangle of $C'$ has a different signed label from the leaf curve in at least one opposite pair. In that pair, every occurrence of the differing signed label on $C'$ is off all family curves. Those vertices lie in the open leaf region and outside the chosen extraction, which is strictly inside $C'$. They are also off the second leaf extraction. There are $|C'|/3\ge2$ of them. Counting in that opposite pair gives the improved bound. This argument allows $C'$ to share other vertices or edges with the original leaf boundary. [ANP25, Lemma 6](https://arxiv.org/html/2311.01672v2#S7) · [Earlier score bound](STRUCTURAL-11.md#long-lifts-and-the-finite-domain)

## 4. The equality case

For $n\equiv0\pmod4$, the two bounds in §3 already give $s\le 3n/4-1$. Let $n=4j+2\ge10$ and suppose every extraction has score at least $s_0=3j+1$. Put $M=2(n-s_0)=2j+2\ge6$. Then $\lambda_f\le M$ for each family and

$$2n+1\le\lambda=\sum_f\lambda_f\le4M=2n+4,qquad 3\le E\le12.$$

In particular $\lambda_f\ge M-3\ge3$ for all four families, so none is empty. Choose two leaves in each family. At least three families have both chosen leaves minimal, since two families with a chosen nonminimal leaf would lose at least four units of the upper bound.

Within each of these three families, if the two leaf boundaries are distinct then each has at least three bad vertices by §2. If the leaf boundaries coincide, the tree has one edge and both sides of that curve are minimal. It has at least $\lceil3(M-3)/2\rceil\ge5$ bad vertices. Count bad-vertex incidences on the distinct selected boundary curves. There are at least 15 incidences. At each bad vertex the count is at most $\ell(v)\le2(\ell(v)-1)$, hence $2E\ge15$. Divisibility gives $E\ge9$, so $\lambda\ge2n+3$. Now *every* leaf of every family is minimal. Any nonminimal leaf could be chosen for §3, giving $\lambda\le4M-2=2n+2$.

Repeat the incidence count with two leaves from each of the four families. A family with a single boundary curve would now contribute at least $\lceil3(M-1)/2\rceil\ge8$, since $\lambda_f\ge M-1$. Every other family contributes at least six. Therefore $2E\ge24$. Since $E\le12$, equality holds throughout. Each family has $\lambda_f=M$, the eight selected leaf curves are distinct, and each has exactly three bad vertices and length six by §2. Every other long curve is entirely good, since equality in the incidence count leaves no bad-vertex incidences for unselected curves. Every leaf curve must have bad vertices by §2, so the region tree of each family has exactly two leaves and is a path.

Fix one family. Its two leaf extractions each have score at least $s_0$, and its curves use exactly $M=2(n-s_0)$ vertices per opposite label pair. These sets thus exhaust all octahedral vertices. In any nonleaf region there are no octahedral vertices in the open region.

## 5. The annulus next to a leaf

An all-good long curve $A=(x_0,\ldots,x_{3k-1})$ has an all-good opposite curve on one side, with a triangulated annulus between them. To prove this, use the short triangle $x_i x_{i+1}w_i$ on each edge. The label of $w_i$ is opposite to the third label of $A$'s base triangle. If $w_i=w_j$, the label of $w_i$ specifies the two distinct labels of its neighbors on both edges. Local bijectivity then makes the two edges identical. Thus the $w_i$ are distinct. At $x_i$ the third short face of its fan is $x_iw_{i-1}w_i$. Glue these two triangles along $x_iw_i$ to form the quadrilateral $x_i x_{i+1}w_i w_{i-1}$. Consecutive quadrilaterals share their side $x_{i+1}w_i$ and close up to an annulus with boundary cycles $A$ and $(w_i)$. All the triangles are faces in the ambient embedding. The $w_i$ cycle covers the opposite triangle and has the same length as $A$. Its vertices have three short faces in the annulus and are good. The annulus is a complementary region of the family curves, with no apex edge from either curve into it.

The first internal curve $A$ next to a leaf curve $C$ exists since $\lambda_f=M>4$ and the two leaf curves contribute four in total. It is all good. Its triangulated annulus lies on the side away from $C$, because $C$ has bad vertices and cannot be the opposite curve just constructed. Consequently the apex neighbors of the $3k$ vertices of $A$ lie in the region between $A$ and $C$. That region has no octahedral vertices off its two boundaries by §4. Every apex there has six neighbors of six distinct octahedral labels, hence the types of $A$ and $C$ must be opposite. Fix a label on $A$. Its $k\ge2$ vertices have distinct apex neighbors in the region. Each such apex uses a different vertex of any fixed label of $C$. There are only two such vertices on $C$, and by §2 at least one has its apex neighbor in the open leaf disk on the other side. This leaves at most one available vertex, a contradiction. $\square$

## Verification and provenance

OpenAI Codex (GPT-6 family) developed the proof, checked the primary-source hypotheses and drafted this note from campaign revision `6592dab`. The topological argument is written and machine-reviewed in this session. Independent human review and Lean verification are outstanding. The proof of the cutoff uses no finite-cover enumeration.
