# An octagon gap that would lower the thrackle edge bound

Stage-1 working lemma, 5 December 2026. Argument developed with OpenAI Codex. The proof has been checked by reading and arithmetic, with no human or Lean review.

Let $D=\mathrm{DB}(8,8,2)$ be two disjoint 8-cycles joined by a two-edge path whose internal vertex is on neither cycle, and let $T=\Theta(2,8,8)$. All exclusions below concern ordinary subgraphs.

**Lemma.** Let $G$ be a connected finite simple graph of minimum degree at least two, other than a cycle, cellularly embedded in the sphere or projective plane with even facial lengths at least six. Assume every connected subgraph on at most 16 vertices contains at most one cycle. If $G$ contains neither $T$ nor $D$, then
$$
62m \le 77n-80\chi.
$$
Here $\chi$ is the surface's Euler characteristic.

**Proof.** Use the charges of Filković, Proposition 4.4, and the corner weights of Song, §4. A long face $F$, of length $d\ge 12$, has final excess $u(F)=d-10-2h/3-o/4$ over 10, where $h,o$ count sides bordering hexagons and octagons. A short face has excess zero. At each degree-two vertex split weight one equally over its long-face corners. Every degree-two vertex has at least one such corner, since Song's Lemma 3 would otherwise give a copy of $T$. Write $Q(F)$ for the weight that $F$ receives. Thus $\sum_F Q(F)=n_2$, and each corner has weight at most one. Consecutive sides with different opposite faces have a common vertex of degree at least three. As in Song, face lengths through 16 have simple boundary cycles, and two different octagons are vertex-disjoint. [Filković, §§4.2–4.4](https://arxiv.org/html/2612.01414v1#S4), [Song, §§2–4](https://hexagonmath.org/pdf/2612.00329v1).

The exclusion of $D$ increases the distance between two different facial octagons from at least two to at least three. Indeed, a shortest path of length two would meet the two cycles only at its endpoints, exhibiting $D$.

We show $Q(F)\le 8u(F)$ for each long face.

- **$d=12$.** Here $h=0$. Each octagon shares at most two sides with $F$. If the cyclic list of octagon sides contains exactly $k\ge 2$ distinct octagons, there are at least $k$ changes of octagon in this list. Each change leaves a disjoint gap of at least three unmarked sides by the distance bound. Thus $o\le \min(2k,12-3k)\le 4$ for integral $k\ge 2$. For $k\le 1$ we have $o\le 2$. If $o\le 2$, then $u\ge 3/2$ and $Q\le 12$. If $3\le o\le 4$, at least two distinct octagons occur. Each maximal consecutive run of octagon sides borders a single octagon because the octagons are vertex-disjoint. There are at least two runs, with four distinct endpoints on the simple boundary, and those corners have weight zero. Thus $Q\le 8$ and $u\ge 1$.
- **$d=14$.** Song's estimates give $u\ge 2$ when $h=0$, $u\ge 8/3$ when $o=0$, and $u\ge 5/3$ when both are positive. In the mixed case choose one maximal run bordering a hexagon and one bordering an octagon. Their four endpoints are distinct because these two short faces are vertex-disjoint. The four corners have weight zero, so $Q\le 10<8(5/3)$. In the other cases $Q\le 14\le 8u$.
- **$d=16$.** Song gives $u\ge 2$, hence $Q\le 16\le 8u$.
- **$d\ge 18$.** Song gives the lower bounds $d/3-3$ in the mixed case, $3d/4-10$ when $h=0$, and $d/3-2$ when $o=0$. All three are at least $d/8$ for $d\ge 18$, so $Q\le d\le 8u$.

The degree sum gives $3n-2m\le n_2$. By conservation of charge, $\sum_F u(F)=2m-10f$, and Euler's formula gives $f=m-n+\chi$. Therefore $3n-2m\le 8(2m-10f)=-64m+80n-80\chi$, as claimed. ∎

For a plane-thrackleable graph omitting $T,D$, Filković supplies the local sparsity and cellular embedding hypotheses on each non-cycle core. Restoring deleted leaves preserves the inequality $62m\le 77n-b$ because adding a leaf increases $77n-62m$ by 15. If every component is a pseudoforest, then $m\le n$. Otherwise apply the additive constant to one non-pseudoforest component and use $62m_i\le 77n_i$ for every other component. Take $b=80$ in general and $b=160$ in the bipartite case. Since $15n\ge b$ at $n\ge 6$ and $n\ge 11$ respectively, this gives the respective integer bounds
$$
m\le\left\lfloor(77n-80)/62\right\rfloor,\qquad
m\le\left\lfloor(77n-160)/62\right\rfloor .
$$
The real bounds improve on the corresponding bounds in Song's Theorem 2 by $(n+5)/1085$ and $(n+10)/1085$, respectively. Song §6 reports a certificate for $T$. A certificate for $D$ would turn this into an unrestricted edge-bound improvement once the exclusions and the transfer above are verified.

Song's Proposition 1 already identifies the 17-vertex dumbbell in the subdivided truncated octahedron that attains the structural inequality. The proof above uses its exclusion to rule out the saturated 12-face case in Song's Lemma 4. Xiang's Theorem 1.2(iv) treats the one-edge connector on 16 vertices. The two-edge connector and the bound above were not found in the literature search. [Song, §§4, 6–7](https://hexagonmath.org/pdf/2612.00329v1), [Xiang, Theorem 1.2](https://hexagonmath.org/pdf/2612.00533v1).
