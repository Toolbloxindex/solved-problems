# Computer-verified non-left-orderability for 78 residual Dunfield census manifolds and two full filling intervals

Internal technical note · 5 December 2026 UTC · research base `5c632e4`.

We certify 78 additional rows in Dunfield's fixed census, raising two published lower bounds. We also certify the full L-space filling intervals of two named cusped parents. The computation uses exact integral homology witnesses and finite sign refutations. Additional short peripheral words provide constraints that can be reused across slopes.

## Census bounds

**Theorem 1.** Among the 307,301 distinct hyperbolic rational homology 3-spheres in Nathan M. Dunfield's census, at least **111,445** have non-left-orderable fundamental group. For at least **191,594** census members, the three statements in Dunfield's Conjecture 1.2 are equivalent. [Primary census](https://doi.org/10.2140/gt.2020.24.2075) · [Counted rows](data/stage8/coverage.json)

Dunfield's Theorem 1.4 supplies hyperbolicity and distinctness. Theorems 1.6 and 5.1 give at least 110,940 non-left-orderable census groups and 191,089 three-way equivalences. The v1.1 publication raises these bounds to 111,367 and 191,516 using disjoint additions of 177 and 250. The present 78 names are distinct from the original known rows and both published additions. Each new row has archive flags `(L_space, orderable, taut) = (1, 0, -1)` before the sign check. The archived Floer classifications and the obstruction to a coorientable taut foliation on an L-space give the three-way equivalence for all 78. The checked certificates therefore raise the first tally to $110{,}940+177+250+78=111{,}445$. The disjoint 80,149 archive rows with nonminimal Floer homology, a left order and a coorientable taut foliation give $111{,}445+80{,}149=191{,}594$. [Dunfield](https://doi.org/10.2140/gt.2020.24.2075) · [Boyer–Gordon–Watson, Conjecture 3](https://arxiv.org/abs/1107.5016v1) · [Published v1.1 bounds](https://doi.org/10.5281/zenodo.24855766) · [Archived release readback](release-7/readback.json) · [Exact tally](data/stage8/bounds.json)

## Full filling intervals

**Theorem 2.** Let $M$ be the compact core of the indicated one-cusped hyperbolic census manifold. In its SnapPy meridian–longitude coordinates, each primitive slope admitting a representative in the following closed cone gives a filling with non-left-orderable fundamental group.

| Parent | Cone generators | Inequalities on a representative |
|---|---|---|
| `o9_20903` | $(0,-1)$, $(1,0)$ | $p\ge 0$, $q\le 0$ |
| `t06728` | $(-1,0)$, $(2,-1)$ | $q\le 0$, $p+2q\le 0$ |

In each case this is the whole archived $\mathbb F_2$ L-space interval, including both endpoints. Signs and homology are checked in the filling group for every slope in the displayed scope. The open cone proof and the two endpoint proofs are separate finite certificates. This establishes the L-space-to-non-left-orderability implication for these two families. [Dunfield's intervals, §4](https://doi.org/10.2140/gt.2020.24.2075) · [Dunfield's data](https://doi.org/10.7910/DVN/LCYXPO)

## Mathematical reduction

Let $G=\langle a,b\mid R\rangle$ be a marked presentation of a one-cusped manifold and let $P(p,q)=\mu^p\lambda^q$, where the images of the peripheral basis $\mu,\lambda$ commute. For each primitive slope $s=(p,q)$, van Kampen identifies the filling group with $G_s=G/\langle\!\langle P(s)\rangle\!\rangle$.

**Integral nonidentity tests.** Write $r$ for the exponent vector of $R$, $f$ for that of $P(s)$, and $z$ for that of a witness word. For a rational homology sphere filling, $d=\det(r,f)\ne0$. The image of the word in $H_1(G_s;\mathbb Z)$ is nonzero if either $\det(z,f)/d$ or $\det(r,z)/d$ is nonintegral. These fractions are the unique coefficients of $z$ in the rational basis $(r,f)$. This test sees the full quotient lattice, including witnesses invisible to the primitive free character modulo the filling. The arithmetic replay compares divisibility and direct rational solutions.

Let $\chi$ be the primitive integral character of $G$. For an interior slope of an oriented positive cone, $\chi(P(s))>0$. If $\chi(z)=0$ and $z$ is nonzero in $H_1(G;\mathbb Z)$, it survives all rational homology sphere fillings, since $\chi(P(s))\ne0$. If $\chi(z)\ne0$, its possible failures are among slopes with $\chi(P(s))$ a positive divisor of $|\chi(z)|$. In an open cone spanned by $u,v$ with positive characters, these slopes form a finite set. For fixed $n$, the positive integers $x=\det(s,v)$ and $y=\det(u,s)$ satisfy
$$
x\chi(P(u))+y\chi(P(v))=n\det(u,v).
$$
This bounds $x$ and $y$. Testing the resulting primitive slopes against the full lattice gives the exact exceptions. A retained witness with $\chi(z)=0$ is nonzero already in the parent because it survives at the certificate's seed slope.

**Permutation nonidentity tests.** Suppose $\rho\colon G\to S_d$ is specified by exact generator images, checked on $R$, and $\rho(w)\ne1$. Put $m=\operatorname{ord}(\rho(\mu))$ and $n=\operatorname{ord}(\rho(\lambda))$. The action factors through $G_s$ whenever
$$
\rho(\mu)^{p\bmod m}\rho(\lambda)^{q\bmod n}=1.
$$
Then $w$ is nonidentity in $G_s$. Intersect these congruence conditions for the actions used in a proof. This uses finite images to witness nonidentity. No orderability property of the image is assumed.

**Peripheral sign constraints.** In $G_s$, the identity of peripheral lattice vectors
$$
\det(s,t)r'-\det(s,r')t=\det(r',t)s
$$
relates powers of $P(r')$ and $P(t)$. In any left order, positive powers have the sign of the element, and negative powers reverse the sign. When both determinants on the left are nonzero, the two signs agree if their product is positive and are opposite if it is negative. If either element is the identity so is the other. The same relation for any simultaneous conjugates follows by conjugating the power identity before applying the sign rule. When a primitive direction is parallel to $s$, its word is killed and both strict sign bits vanish. The two bounding rays suffice to get opposite signs on the whole open cone. The shorter-direction pass adds more such implications and records the exact determinant inequalities on which each retained implication depends.

**Finite contradiction.** A positive or negative sign on each word is encoded by two mutually exclusive bits. If $xyz=1$, a positive factor requires a negative factor among the others, and conversely. This follows from closure of the positive and negative cones under products in a left order. Identity words and every claimed product equality are checked by free reductions or by explicit relator-derived rewrites. A witnessed nonidentity word must have a strict sign. When used, an anchor chooses its positive orientation by reversing the hypothetical order. Two exact reverse unit propagation checkers replay each unsatisfiable core. Hence every admissible primitive slope in its domain has a non-left-orderable filling group. The discovery solver and finite-action enumerator are separate from certificate validation.

The positive-cone conditions generalize the earlier two-boundary-word tests. Dunfield's nonordering trees likewise use exact identity and nonidentity data. Lisitsa, Nie and Vernitski §2.1 discuss the need for inequalities when using finitely presented groups in automated reasoning. Clay and Lu give distinct slope-detection arguments for families of fillings. [Dunfield, §§5–6](https://doi.org/10.2140/gt.2020.24.2075) · [Lisitsa–Nie–Vernitski](https://doi.org/10.1007/s10817-025-09734-9) · [Clay–Lu](https://arxiv.org/abs/2505.01564v1)

## Certificate domains and one small example

The two full interiors use proof indices 0 in `first-o9_20903.json` and `first-t06728.json`. Every nonidentity premise in the first interior proof has primitive-character magnitude 1 or 2. The character of every positively oriented interior slope is at least 6. The second interior proof has one witness exponent vector $(-1,0)$ of character magnitude 1. Its interior filling character is at least 3. Thus even the cyclic character modulo the filling proves every needed interior premise on these two parents. Both an integral grid and a scan in barycentric coordinates found zero excluded slopes. The endpoint proofs separately check the killed rays or their determinant sign consequences.

| Parent | Interior clauses | Endpoint proof indices in the closure file | Archive endpoint evidence |
|---|---:|---|---|
| `o9_20903` | 180 | 0 and 12 | Both labelled `graph_L_space` |
| `t06728` | 414 | 0 and 4 | One labelled `finite`, the other `m146(5,1)` with orderability flag $-1$ |

The endpoint claims independently recheck cases whose non-left-orderability already follows from the archived topology or orderability classification and the graph-manifold L-space theorem. The endpoint fills contribute zero rows to Theorem 1. The two parents account for 11 and 3 of its 78 improvements. The rest of the census and orderability on complementary slope arcs remain open within this note. [Dunfield, Theorem 4.8 and §4](https://doi.org/10.2140/gt.2020.24.2075) · [Hanselman, J. Rasmussen, S. D. Rasmussen and Watson](https://arxiv.org/abs/1508.05911v3) · [Boyer and Clay](https://doi.org/10.1016/j.aim.2017.01.026) · [Endpoint and interior receipts](data/stage8/families.json)

A 29-clause certificate for `s437`, proof index 0 in its short-word receipt, illustrates an interior domain using more than the two interval boundaries. Its marking has relator `aabbbaaBaaaaaBaaaaaB`, peripheral basis `aabb`, `aaBaaaB`, and uppercase letters denote inverses. The relator exponent vector is $(14,0)$. Its sole nonidentity witness is $a^{-1}$, whose nonzero parent torsion class survives every rational homology sphere filling. The proof uses the simultaneous conjugates by $a$ of the rays $(1,0)$, $(0,1)$ and $(-1,1)$. The recorded determinant conditions reduce to $-pq>0$ and $q(p+q)>0$. For every primitive representative with $q>0$ and $-q<p<0$, these conditions hold within the archived open cone, the witness survives, and the same three RUP additions refute the sign formula. This illustrates how short peripheral words can give an exact open subcone even when the proof of a larger region is unavailable. [Marked input](data/stage8/inventory.json) · [The 29-clause certificate](data/stage8/short-s437.json) · [Replay](data/stage8/algebra.json)

## Reproduction and limits

Run from the campaign root. The Boolean and family replays use Python 3.14.4 and the standard library. The topology replay uses SnapPy 3.3.2 and the pinned Dunfield archive. Search used PySAT 1.9.dev25 with Glucose4 and low_index 1.3. Computations ran at nice 10 with at most six computation processes on an Intel Core i5-10400.

```sh
sha256sum -c data/stage8/SHA256SUMS
nice -n 10 python3 -B code/stage8_replay.py --offline first closure short
PYTHONPATH=.scratch/deps nice -n 10 python3 -B code/stage8_binding.py --offline
nice -n 10 python3 -B code/stage8_families.py --offline
```

The two RUP implementations replayed 97 compact cores with 13,779 premises and 1,300 RUP additions. The topology pass reproduced 15 marked presentations and 459 archived filling slope labels. The 78 accepted rows have 67 direct same-name bindings and 12 alternate filling identifications via exact tetrahedron gluing maps, with one row having both kinds of evidence. The 300 aliases produced zero proof-tree filename matches. The bounded precedence screen found zero matches to its Whitehead-link test region and zero `v2503` aliases. The checked literature yielded neither aggregate bound nor a whole-interval proof for either named parent. Earlier results may cover individual surgeries under additional descriptions. [Algebra receipts](data/stage8/algebra.json) · [Exact topology bindings and precedence screen](data/stage8/topology.jsonl) · [Clay–Lu, Theorem 1.2](https://arxiv.org/html/2505.01564v1) · [Nie, Theorem 1.5](https://arxiv.org/abs/2003.14296v1)

The algebra uses integer and rational arithmetic with explicit rewrite and sign records. The counting argument imports Dunfield's hyperbolicity, distinctness and Floer inputs and trusts SnapPy's extraction of marked groups and triangulations. Shana Yunsheng Li's 10-tetrahedron data count parent–slope descriptions, and comparison by filled isometry class remains a separate problem. Human expert review and Lean formalization remain pending. OpenAI Codex (GPT-6 family) carried out the literature and mathematical work, developed and replayed the code, and drafted this note. Independent review is requested for this edition. [Li, §4.3 and Theorem 17](https://arxiv.org/html/2512.02142v2#S4.SS3) · [Archive hashes](data/stage8/archives.jsonl)
