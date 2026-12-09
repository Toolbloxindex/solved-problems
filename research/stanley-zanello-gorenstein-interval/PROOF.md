# Middle-entry intervals with a prescribed deficit in Gorenstein Hilbert functions

The accompanying PDF contains the full written proofs of the interval and existence theorems.

## Result

Let $e\ge6$ be the socle degree, $d=\lfloor e/2\rfloor$, and $r\ge1$ the codimension of a standard graded Artinian Gorenstein algebra. Write $N_i(s)=\binom{s+i-1}{i}$. Prescribe $h_i=N_i(r)$ for $0\le i<d-1$ and $h_{d-1}=a=N_{d-1}(r)-c$, with $0\le c\le r-1$, and fix the upper half by symmetry. Set $U=N_d(r)-cr+\binom{c}{2}$. Over an algebraically closed characteristic-zero field, if $N_d(r-c)\ge a$, every attainable middle entry $b=h_d$ extends to the full integer interval $[b,U]$. In odd socle degree the two middle entries vary together. Over every characteristic-zero field all entries in $[a,U]$ occur. If a standard graded Artinian Gorenstein algebra of the same socle degree and codimension $s$ has middle drop $\delta=h_{d-1}-h_d>0$, then for $r\ge s+1$ the attainable entries contain $[a-\delta\lfloor(r-1)/s\rfloor,U]$ for every allowed $c$. One can take $s=3+\binom{e+1}{2}$ and $\delta=e-2d+1$.

## Proof outline

Write each Hilbert entry as the rank of the pairing that multiplies two polynomials and applies a functional in the socle degree. Evaluation at a point adds a rank-one term to each pairing. Choose a point that satisfies all fixed lower-degree relations and at which some middle-degree relation is nonzero. Its evaluation is independent of the old middle pairing on both sides, so the middle rank increases by one and the lower ranks stay fixed. The same kernel argument applies to the rectangular pairing in odd socle degree.

Over an algebraically closed field the reduced zero locus of the degree-$d-1$ relations has an affine cone of dimension at least $r-c$. Its coordinate ring has at least $N_d(r-c)$ independent degree-$d$ classes, by homogeneous Noether normalization. Under the binomial condition this gives a point for each middle increment below $a$. The degree-$d-1$ relations stay fixed throughout these increments.

For the band over the original field, start with disjoint copies of a smaller algebra and reserve a variable for a pure power. The starting middle drop is the sum of the drops in the copies. Choose $c$ relations in the annihilator whose zero locus is a union of linear spaces defined over the field. Evaluations on these spaces fill the lower ranks and preserve the middle drop. Once the lower ranks reach the prescribed values, the same evaluations fill the middle entries individually. Counting distinct leading monomials of linear multiples of the $c$ prescribed relations gives the sharp upper endpoint. The PDF contains both proofs and the explicit full Perazzo example.

## Source and verification

Zanello posed the conjecture and proved the middle-direction result for zero deficit. Park, Stanley and Zanello proved all directions through socle degree five. The unimodal band also follows from the prior realization of Stanley–Iarrobino sequences. The prescribed positive-deficit interval and the nonunimodal band use evaluations on the locus of the lower relations. [Zanello, Conjecture 1.1(ii) and Theorem 2.3](https://arxiv.org/abs/0705.0806v2) · [Park, Stanley and Zanello, Conjecture 1.1 and Corollary 3.5](https://arxiv.org/abs/1804.08745v2) · [Harima, Theorem 1.2](https://doi.org/10.1090/S0002-9939-1995-1307527-7) · [Migliore and Nagel, Theorem 1.1](https://arxiv.org/pdf/math/0103197v1#page=3)

OpenAI Codex (GPT-6) assisted with the proofs, code and exposition in December 2026. A separate Codex session reviewed both written proofs and checked representative exact rational ranks independently. Human specialist review and Lean formalization are pending. [Replay instructions](REPLAY.md)
