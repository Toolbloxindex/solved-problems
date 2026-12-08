# A computer-assisted proof of simple Ehrhart roots in [-1,0) for all compositions (1,b,1,d)

Every four-part composition of the form $(1,b,1,d)$ has distinct real Ehrhart counting roots in $[-1,0)$.

## Result

Let $E_\sigma(u)$ be the Ehrhart counting polynomial of the composition polytope $Q_\sigma$. For every pair of positive integers $b,d$, the polynomial $E_{(1,b,1,d)}$ has $b+d+2$ simple roots. One is $-1$ and the other $b+d+1$ belong to $(-1,0)$.

For any composition $\tau$ of weight $m$, the suffix kernel $f_\tau(t;x)$ satisfies $f_\tau(1-t;1-x)=(-1)^m f_\tau(t;x)$. For every $b,c\ge1$ and $0<t<1$, the polynomial $x\mapsto f_{(b,c)}(t;x)$ has $b+c$ simple roots in $(0,1)$.

For every composition of at most three parts, all Ehrhart counting roots lie in $[-1,0)$. For fixed positive first two parts and any suffix of weight $m\le7$, the quotient by the first-part binomial has $b+m$ simple roots in $(0,1)$ in the shifted variable $x=u+1$, where $b$ is the second part. At each positive suffix weight through seven, the quotients and their nonzero nonnegative linear combinations have a common strict interlacer. An exact computation covers every composition through size 18.

The edition also proves real-rootedness for arbors of height at most two with singleton internal vertices and arbitrary positive leaf weights. Adding a singleton leaf to a singleton root gives weak interlacing. The minimum size with a nonreal pair is 76 within the specified family of singleton arbors built from stars under two successive singleton vertices.

## Source and scope

Frédéric Chapoton posed the interval-root problem for arbors. Yuran Xiu disproved it with a branching tree. Christos A. Athanasiadis posed the composition-polytope assertion as Conjecture 1.4. The present results establish infinite families within that conjecture. Real-rootedness for unrestricted compositions and for all $(a,b,1,d)$ remains open. [Chapoton, Conjecture 2.2](https://arxiv.org/pdf/2503.04247v2#page=12) · [Xiu, Theorem 1.1 and §3](https://hexagonmath.org/pdf/2610.00235v2) · [Athanasiadis, equation (1) and Conjecture 1.4](https://link.springer.com/article/10.1007/s00026-026-00812-2)

## Proof

The shifted subset count expresses the normalized polynomial as a beta integral. For $(1,b,1,d)$, the constraint at the third block removes a single term from the merged three-part count. The imaginary part of the resulting complex amplitude agrees with a reference amplitude. At a real-axis crossing, a two-by-two determinant compares the real parts. A weighted Hilbert transform and a comparison of beta tails at equal density levels bound this determinant. For $b=1$ two exact Bernstein certificates give its remaining signs. The continuous argument then reaches $b+d+1$ distinct multiples of $\pi$, accounting for every quotient root. [Full proofs](arbor-ehrhart-real-roots.pdf)

## Verification

The four-part theorem combines a written proof with exact rational arithmetic. The replay regenerates both Bernstein certificates, checks selected Ehrhart polynomials by two lattice counts and exact Sturm division, and tests the kernel identities on rational inputs. This edition also gives a certified negative phase determinant for $(1,1,5,30)$ at $x=7/8$. The counting polynomial of that composition has 37 simple real roots in the required interval. Human expert verification is pending, and this edition has no Lean formalization. [Verification appendix](arbor-ehrhart-real-roots.pdf)

## References

- Frédéric Chapoton, *On posets and polytopes attached to arbors*, §1 and Conjecture 2.2. [Journal](https://doi.org/10.7146/math.scand.a-159563)
- Christos A. Athanasiadis, *Lattice Point Enumeration of Polytopes Associated to Integer Compositions*, equation (1), Conjecture 1.4 and §4. [Journal](https://doi.org/10.1007/s00026-026-00812-2)
- Richard P. Stanley and Jim Pitman, *A Polytope Related to Empirical Distributions, Plane Trees, Parking Functions, and the Associahedron*, equations (6) and (33), Theorems 12 and 13. [Journal](https://doi.org/10.1007/s00454-002-2776-6)
- Yuran Xiu, *An Arbor Polytope with Nonreal Ehrhart Roots*, Theorem 1.1, Lemmas 2.1–2.2 and §3. [Preprint](https://hexagonmath.org/pdf/2610.00235v2)
- Tomás Correia, first edition (7 December 2026), Theorems 1–3, and second edition (8 December 2026), Theorems 1–7 and Proposition 8. [Version 1.0](https://doi.org/10.5281/zenodo.24949357) · [Version 2.0](https://doi.org/10.5281/zenodo.24960790)

## Credits and license

Chapoton and Athanasiadis formulated the root problems. Gemini 4 Neon proposed the four-part proof and kernel reductions. OpenAI Codex (GPT-6, December 2026) rederived the retained mathematics, checked the literature, regenerated the certificates and drafted the consolidation. A separate Codex session independently reviewed the proofs and replayed the calculations. Codex assisted with publication preparation. Text and PDF are licensed CC BY 4.0 and code Apache-2.0. [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0)
