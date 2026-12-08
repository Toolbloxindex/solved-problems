# Hyperbolicity for raccoon diagrams through seventeen crossings

**Theorem.** If a knot or link in $S^3$ admits a raccoon diagram on a Heegaard sphere with at most seventeen crossings, then its complement is hyperbolic.

This proves the stated crossing range of Riley and Taylor's Conjecture 1.3. The unrestricted patch-only case remains open. [Riley and Taylor, Conjecture 1.3](https://arxiv.org/pdf/2612.02181v1#page=3)

### The ring case and the finite reduction

Riley and Taylor's Theorem 1.2 gives hyperbolicity whenever a raccoon diagram has a ring. Their Proposition 6.1 gives nonsplitting, noncomposition and atoroidality for a raccoon diagram on a sphere. Thus hyperbolization reduces the patch-only case to excluding the unknot and links with Seifert-fibered exteriors. The latter include ordinary torus links and links with one or both core circles adjoined. [Riley and Taylor, Theorem 1.2 and Proposition 6.1](https://arxiv.org/abs/2612.02181v1) · [Jaco and Shalen, p. 157](https://doi.org/10.1090/memo/0220) · [Thurston, Theorem 2.3](https://doi.org/10.1090/S0273-0979-1982-15003-0) · [Boyer, Gordon and Hu, §3](https://arxiv.org/abs/2402.15914v1)

### Counting the patch-only diagrams

A spherical shadow with $c\ge2$ crossings is prime exactly when its planar dual is a simple quadrangulation on $c+2$ vertices. A dual loop would come from a bridge, which is impossible for a connected even-degree graph. Parallel dual edges correspond to a curve crossing two distinct shadow edges and separating crossings. The only two-crossing prime shadow is the dual of the square. Its nonalternating assignments represent the two-component unlink, excluded by Definition 2.7. Zero crossings fail primality and the spherical one-crossing shadow is alternating. [Riley and Taylor, Definition 2.7](https://arxiv.org/pdf/2612.02181v1#page=7)

Every patch uses at least nine crossings: one center, four peripheral endpoints of nonalternating edges and four distinct bar endpoints. Lemmas 3.5–3.7 give the requisite disjointness. Thus a patch-only diagram through seventeen crossings has one patch. Its center is the crossing to flip in an alternating assignment of the shadow. The dual face of this crossing marks its four corners. A common unmarked neighbor of two marked corners violates (R2). The remaining tests examine boundary incidences and bars at adjacent alternating faces. Both alternating assignments are tested since (R4) refers to underedges. [Riley and Taylor, Example 2.10 and Lemmas 3.5–3.7](https://arxiv.org/abs/2612.02181v1)

The plantri generator visits 72,791,045 shadows including the excluded two-crossing map. From three through sixteen crossings no patch-only assignment qualifies. At seventeen crossings there are twenty assignments on eighteen maps. These are counts of signed assignments and shadows. The PDF gives the complete tests and the replay archive records every witness. [Brinkmann et al., Theorem 1](https://doi.org/10.1016/j.disc.2005.10.005) · [plantri 5.8 guide, option `-q`](https://users.cecs.anu.edu.au/~bdm/plantri/plantri-guide.txt)

### Excluding the nonhyperbolic candidates

The four one-component assignments have determinants 81, 151, 339 and 429, so none represents the unknot. For an ordinary torus link $T(p,q)$ up to reflection and parameter exchange, the crossing bound gives $2\le p\le q$ and $(p-1)q\le17$. The component count, linking magnitudes and determinant leave just one comparison, with $T(2,4)$. Its bracket span is 16, while the assignment has span 56. This also excludes the Hopf link. [Murasugi, Proposition 7.5](https://doi.org/10.1090/S0002-9947-1991-1000333-3) · [Kauffman, §2](https://doi.org/10.1016/0040-9383(87)90009-7)

For the core cases, the pairwise linking numbers and the crossing number of each regular component bound the slope parameters, apart from an unknotted regular-fiber case with constant determinant. Evaluating the Alexander polynomials at $-1$ excludes all two-core models and leaves one one-core comparison, with a regular fiber $T(2,q)$ for odd $q$. The observed component spans are 0 and 24. For $q=1$ the model spans are both zero. For odd $q\ge3$ they are 0 and $4q$, which differ from the observed spans. Hyperbolization now applies to all surviving assignments. [Boyer, Gordon and Hu, Propositions 5.9 and 5.11](https://arxiv.org/pdf/2402.15914v1#page=33) · [Kauffman, Theorem 2.10](https://doi.org/10.1016/0040-9383(87)90009-7)

## Verification

The proof uses exact enumeration and integer polynomial arithmetic. Independent machine review reproduced the enumeration, checked the signed diagrams, and compared state sums and determinants computed using separate implementations. The proof uses Riley and Taylor's topology results and the completeness of the plantri generator. Human expert review and Lean kernel verification are pending. [Replay instructions](REPLAY.md)

OpenAI Codex (GPT-6 family, 8 December 2026) assisted with the mathematical analysis, implementation and exposition. Gemini 4 Neon independently reviewed the argument and reproduced the finite checks. The author takes responsibility for the content as published.
