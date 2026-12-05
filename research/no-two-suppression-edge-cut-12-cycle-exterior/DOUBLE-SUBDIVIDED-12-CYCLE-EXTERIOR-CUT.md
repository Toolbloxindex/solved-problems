# Two-edge cuts through two spokes of a 12-cycle exterior

**Theorem (computer-assisted).** Let $G$ be a counterexample of minimum $|V|+|E|$ to William Thomas Tutte’s nowhere-zero 5-flow conjecture. Let $C$ be a 12-cycle for which the vertex-deleted exterior $H=G-V(C)$ is connected and bridgeless. In the cubic graph obtained by suppressing the degree-two vertices of $H$, no two-edge cut consists of two edges each created by a suppression.

Together with the project’s connectedness and bridgelessness theorems, this applies to every 12-cycle of a smallest counterexample. Two-edge cuts containing an edge already present before suppression and the girth-13 goal remain open in the verified material. [Connectedness](https://doi.org/10.5281/zenodo.24866165) · [Bridgelessness](https://doi.org/10.5281/zenodo.24866692)

## Cut and closures

The structural inputs are that $G$ is simple, cubic and cyclically 6-edge-connected, and its girth is at least 12. The cycle $C$ is chordless. Its twelve spokes have distinct outside endpoints, and no two such endpoints are adjacent. A chord, a shared endpoint or adjacent endpoints would give a cycle of length at most seven, eight or nine, respectively, using a shorter arc of $C$. Thus the degree-two vertices of $H$ are exactly the spoke endpoints and are independent. Suppression preserves connectivity and bridgelessness and yields a cubic graph $K$, with each edge of $K$ corresponding to a single edge or a two-edge path of $H$. [Martin Kochol, 2004](https://doi.org/10.1016/S0095-8956(03)00080-7) · [Radek Hušek, Peter Korcsok and Robert Šámal, Theorem 4, 2016](https://bgw.labri.fr/2016/bgw2016-booklet.pdf#page=168)

Suppose two edges created by suppression form a cut of $K$. Its two sides are connected, since every component after removal has at least two cut incidences and there are four incidences in total. Both sides contain cycles. Indeed, a side on $n>0$ vertices has $(3n-2)/2=n-1+n/2$ internal edges. Restoring the suppressed vertices away from the cut gives two connected cyclic subgraphs $A,B$ of $H$. The two connections are paths from $A$ to $B$ with respective intermediate vertices $u,v$, and each intermediate vertex has a spoke to $C$. Each end has at least four spokes, because its cut in $G$ contains exactly its spokes and two path edges, and its complement contains $C$. Thus there are four and six spokes or five and five spokes on the ends.

Label the vertices of $C$ by $0,1,2,3$ according to whether the spoke ends in $A,B,u,v$. For a cut of $G$ keeping $A,B$ intact on opposite sides, place $u,v$ on the sides of their respective cycle neighbors. The cut then counts two path edges, plus the cycle edges crossing the chosen partition of $C$ and the end spokes going across it. Each side contains a cycle, so the resulting size must be at least six for every partition of $C$. The finite check tests this necessary condition on all label words. Rotations, reversals, exchange of $u,v$, and exchange of the equal-size ends preserve admissibility and the gluing property. They simply change indexing or the scalar normalization of the same flow.

For each end, regard every spoke and path incidence going out of it as a terminal. Close all terminals to one new vertex, retaining each interior edge. The closure is bridgeless. A bridge of the end itself must separate the two path incidences, since otherwise it is also a bridge of $H$. The new vertex joins those incidences. Other interior edges already lie on cycles. Each added edge lies on a cycle via a second added edge and a path in the connected end, with parallel edges allowed. The closure adds one vertex and at most eight edges and deletes at least the twelve vertices and twelve edges of $C$. Minimality and Tutte’s modular equivalence give a nowhere-zero flow over $\mathbb F_5$ on each closure. Its restriction gives a nonzero terminal count vector for that end. [William Thomas Tutte, *A contribution to the theory of chromatic polynomials*, 1954, pp. 83–84](https://doi.org/10.4153/CJM-1954-010-9)

## Compatibility and count ranks

Orient the two connections from $A$ to $B$ and the spokes toward $C$. Write the outward end boundaries as $(a,1,r)$ and $(b,-1,s)$, with the last two entries for the paths through $u$ and $v$, respectively. Scaling the whole end flow gives the indicated first-path normalization for each end. For any nonzero relative scale $t$ on $B$, the two directed edges into $u,v$ from $A$ carry $1,r$ and the edges out toward $B$ carry $t,-ts$. The spoke values at $u$ and $v$ must therefore be $1-t$ and $r+ts$. Choose $t\in\{2,3,4\}$ with $r+ts\ne0$. At the cycle vertices the values arriving on the spokes are the entries of $a,tb$ and these two values, interleaved by the label word. They sum to zero. A boundary pair is compatible if some allowed $t$ and some initial nonzero cycle-edge value give only nonzero edge values after successively adding the incoming spokes. If both counts on a compatible pair are positive, the two end flows, the paths, the spokes and the cycle edges give a nowhere-zero flow on $G$.

For $m$ end terminals, make the incidence matrix whose rows are balanced nonzero boundaries with the fixed first-path entry. Its columns are partitions of the terminals into blocks, with an entry $1$ if each block sums to zero and $0$ otherwise. Singletons give zero columns. The end flow-count vector is in this matrix’s rational column space. To see this, use inclusion–exclusion over internal edges set to zero. For any fixed set of remaining edges, prescribed terminal values extend precisely when they sum to zero on every connected component. This follows by eliminating along a spanning forest. Counts on that balanced domain equal the fixed incidence kernel size. The terminal partition into components therefore gives one incidence column with a signed coefficient. [Zhentao Li, *Algebraic Methods for Reducibility in Nowhere-Zero Flows*, 2007, §2.2](https://www.collectionscanada.gc.ca/obj/thesescanada/vol2/002/MR35279.PDF#page=34)

The rational rank of the incidence matrix is

$$
R_m=\frac{4^m+10\cdot2^m+20+44(-1)^m}{120}.
$$

For completeness, simultaneous permutation of the five labels on $(\mathbb C^5)^{\otimes m}$ has invariant subspace spanned by the indicators of assignments constant on each block of a terminal partition. Each exact equality pattern is obtained by subtracting strictly coarser patterns. Project each factor to the four-dimensional sum-zero space $W$. This is an equivariant projection, so the image of the invariant subspace is the invariant subspace of $W^{\otimes m}$. In additive Fourier coordinates the projection discards zero frequencies in each slot. Each remaining coordinate of a projected indicator is zero unless every block has frequency sum zero, in which case it is $5^{|P|-m}$ for the partition $P$. The unrestricted matrix on nonzero frequencies therefore has complex rank $\dim (W^{\otimes m})^{S_5}$. Unbalanced rows are zero, and each orbit under simultaneous nonzero scalar multiplication consists of identical rows and has one representative satisfying the first-path normalization. The rank is unchanged by these restrictions. The dimension is the average of $(\operatorname{fix}(\sigma)-1)^m$ over $S_5$. The multiplicities of $5,3,2,1,0$ fixed labels are $1,10,20,45,44$, giving the formula. Rational and complex rank agree by the minor criterion. In particular $R_6=40$, $R_7=147$ and $R_8=568$. [Tomás Correia project, span paper, Theorem 1](https://doi.org/10.5281/zenodo.24862778)

## Finite proof

In a counterexample every compatible pair has at least one zero count. Maintain sets of rows proved to have zero count, starting with empty sets. If a candidate end boundary has positive count, all compatible rows on the other end have zero count. If those rows together with the other end’s known zeros attain rank $R_m$ over $\mathbb F_2$, a maximal minor with odd determinant makes them span the whole rational row space. Vanishing on their union would make the other end count vector identically zero, contrary to its closure flow. The candidate must therefore have zero count. Repeating this rule is valid on either end. A rank-$R_m$ set of forced-zero rows on either end is a contradiction.

| Spokes at the ends | Labelled orders tested | Cut-admissible orders | Verified symmetry classes |
| --- | ---: | ---: | ---: |
| 4 and 6 | 27,720 | 18,480 | 409 |
| 5 and 5 | 33,264 | 24,024 | 282 |
| Total | 60,984 | 42,504 | 691 |

For every representative, the verifier checks compatibility, rebuilds the two incidence matrices and applies the forced-zero rule to a contradiction. Both connector values vary apart from the one scalar normalization on each end. The computation uses exact integer and binary arithmetic. It permits connected ends of arbitrary order, including ends with internal bridges.

## Replay and provenance

From the campaign directory:

```bash
mkdir -p .scratch/stage6
TMPDIR="$PWD/.scratch/stage6" nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic \
  code/stage6_verify_double_cut.cpp -o .scratch/stage6/verify
nice -n 10 .scratch/stage6/verify
```

The replay enumerates every labelled order, tests cuts by explicit subsets of the cycle vertices, groups orders by symmetries, enumerates incidence columns by restricted-growth partitions, and checks all possible initial cycle-edge values as a bit mask. With GCC 15.2.0 on one Intel Core i5-10400 core the run took 42.31 seconds and verified 323,303 forced-zero steps. The empty-compatibility control was rejected. The discovery implementation used a chain dynamic program for cuts and a different partition enumeration and pivot direction. The two implementations were produced in the same session. [Verifier](code/stage6_verify_double_cut.cpp) · [Replay and hashes](data/stage6-double-cut-verification.txt)

OpenAI Codex (GPT-6) developed the graph argument, ran the literature search and computations, and wrote the exposition on 5 December 2026 UTC. This is a standalone follow-up to the Tomás Correia project’s span, positivity, connectedness and bridgelessness results. Independent review, human expert verification and Lean formalization remain outstanding. [Positivity paper](https://doi.org/10.5281/zenodo.24864519)
