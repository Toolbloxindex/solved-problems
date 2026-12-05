# Orientation-reversing exceptional filling pairs in the exact-ten census

2026-12-05 UTC · internal readable edition · computer-assisted; machine-reviewed only. No publication.

## Result

Let $M$ range over the orientable finite-volume one-cusped hyperbolic 3-manifolds of **minimal** ideal size exactly ten. Give $M$ either orientation and use its extending orientations on the closed fillings. A slope is a primitive peripheral pair modulo simultaneous sign; an exceptional slope gives a nonhyperbolic filling.

Among the **540,610** unordered pairs of distinct exceptional slopes on a common parent, **exactly 38** give orientation-reversingly homeomorphic fillings, one pair on each of 38 parents. These fillings are chiral, so these are also exactly the 38 coincidences up to unoriented homeomorphism. Exactly **36** pairs are exchanged by a self-homeomorphism of the parent. The other two are `o10_071801` at $(-1,1),(0,1)$ and `o10_144124` at $(1,0),(1,1)$, in Li's marking. In fact neither of these two parents has an orientation-reversing self-homeomorphism. Slope intersection number is one for 37 of the pairs; the distance-two pair is the previously reported `o10_148196` at $(-1,1),(1,1)$.

## Source and scope

This is an exact finite classification of **exceptional** reversing coincidences. It does not count reversing coincidences with hyperbolic fillings. Mixed exceptional/hyperbolic pairs cannot coincide. The assertion of *no oriented coincidence* is **prior work**, not the contribution of this edition: Matthias Goerner, Robert C. Haraway III, Neil R. Hoffman and Maria Trnkova prove it for all slopes on the one-cusped census through eleven tetrahedra, including the parents here, in Theorem 1.1 and Proof 17.1 of [*Verified Length Spectrum and Margulis number for Hyperbolic 3-Manifolds*, arXiv:2609.26663v1](https://arxiv.org/html/2609.26663v1#S17), submitted 22 September 2026. That proof itself identifies the reversing pair on `o10_148196`. Our December exact oriented computation is retained as a corroboration for the exceptional subset.

[Shana Yunsheng Li, *The complete 10-tetrahedra census of orientable cusped hyperbolic 3-manifolds*, Theorems 1 and 14 and §4.1](https://arxiv.org/html/2512.02142v2), and the [census files v2.1](https://doi.org/10.7910/DVN/BFEXZA) give the exhaustive marked parent and exceptional-slope input. The **37** same-parent equal-name pairs in Li's separate 428,369-row recognition table are exactly the other 37 pairs in our result, including the two non-induced ones; neither slope of the `o10_148196` pair is named in that file. Thus all positive cases are visible in prior work, directly or as equal-name entries. We do not claim these examples as discoveries. Li's recognition table does not compare every pair up to homeomorphism (including its unnamed fillings) or give the parent-action split. [Qiuyu Ren, *Families of cosmetic surgeries*](https://doi.org/10.1093/imrn/rnag273), acknowledgments, reports a nonexhaustive 10/11-tetrahedron experiment; his Theorem 1.5 constructs asymmetric $S^3$ knots with chiral hyperbolic surgeries, not an exceptional census count. [David Futer, Jessica S. Purcell and Saul Schleimer](https://doi.org/10.20382/jocg.v16i1a19), Theorems 4.3 and 4.6, concern the oriented conjecture through nine tetrahedra and the chiral conjecture for knots in $S^3$ through 15 crossings, respectively. None of these checked passages gives the exhaustive 38/36/2 classification.

## Exhaustive and positive checks

We use Li's 144,016 marked parents and 439,898 distinct exceptional slopes; the counts include the 56 parents with no exceptional slope. The two exact first-homology passes agree on the 3,745 tied pair keys. The following are **disjoint closing cases**, not tentative candidate counts.

| Check | Pairs |
|---|---:|
| Distinct integral first homology | 536,865 |
| Distinct multisets of cover homology at an index from 2 through 6 | 2,746 |
| Topological separation on exactly recognized triangulations | 954 |
| Separating finite images of the fundamental groups | 7 |
| Reversing homeomorphism | 38 |
| **Total** | **540,610** |

See [the original exact computation](EXCEPTIONAL-TEN.md) and [its independent replay](REDTEAM-2.md) for the explicit lens, Seifert and JSJ comparisons, the seven finite-image certificates and the independent chirality obstructions. Homeomorphism is not decided by comparing display names. Symmetry witnesses for the 36 induced cases are combinatorial maps of marked parent triangulations with peripheral determinant $-1$. For the two other cases, signed closed triangulations of one filling and the orientation reverse of the other match combinatorially. The positive witnesses were also reproduced with direct filling and retriangulation during the independent replay. Chirality follows from the known oriented theorem as well: a reversing self-map of either filling would compose with the reversing match to produce a preserving match of distinct slopes.

## Independent check of the parent-action split

Let $h$ be the primitive rational homological longitude and choose $e$ such that $(e,h)$ is an oriented lattice basis (determinant 1 in the marked basis). Here $h$ is computed from the peripheral words in rational abelianization. By Mostow–Prasad rigidity a parent self-homeomorphism induces the cusp action of an isometry, which preserves the line of $h$ and the Euclidean similarity class of the cusp. An associated linear similarity preserving the lattice has scale 1 by covolume. An orientation-preserving action preserving the line is therefore $I$ or $-I$ and is trivial on slopes. An orientation-reversing slope action, after possibly negating its matrix (which does not change its action on slopes), must have

$$ h\longmapsto -h,\qquad e\longmapsto e+k h,\qquad k\in\mathbb Z.$$

Write $E,H$ for the translations of $e,h$ in a cusp of any scale. Preservation of their inner product requires

$$k=k_*=-2\,\operatorname{Re}(E\overline H)/|H|^2.$$

For a putative exchange, orient the two slopes to have the same nonzero $e$-coefficient $p$, writing them as $pe+qh$ and $pe+q'h$. Then the required integer is $(q+q')/p$. These representatives can be chosen for every distinct equal-$H_1$ pair. Indeed, the boundary has rank-one image in rational homology; for $p\ne0$, quotienting $\mathbb Z^{b_1(M)}\oplus T$ by the filling slope drops the free rank by one and gives torsion order $|p|d\,|T|$, where $T=\operatorname{Tor}H_1(M)$ and $d$ is the content of the free image of $e$. The unique slope with $p=0$ does not drop the rank. Thus two distinct slopes with the same filled $H_1$ must have $p\ne0$ and the same $|p|$, also checked directly in the run.

Verified cusp shape intervals exclude $k=k_*$ for **3,704** of the 3,745 tied pairs. Of the other 41, **15** positive exchanges are on the marked input triangulations and **21** on verified canonical retriangulations. Three verified canonical automorphism enumerations exclude exchange. For the last two, the optional canonical fallback did not run without `fpylll`; fresh exact index-two-cover homology differs, which excludes exchange regardless of the parent canonical structure. No failure to obtain a certificate was treated as a negative answer.

For the two coincidences which are not induced, the exact rational post-check even puts $-1<k_*<0$ for the indicated bases and proves that their normalized squared lengths differ:

| Parent | $e,h$ in Li's marking | For the first and second slope, respectively |
|---|---|---|
| `o10_071801` | $(0,1),(-1,2)$ | $[1.290,1.291]$ and $[1.169,1.170]$ |
| `o10_144124` | $(1,0),(2,1)$ | $[0.883,0.884]$ and $[1.438,1.439]$ |

The decimals are rounded **outward**. The distinct lengths already preclude exchange. The nonintegrality proves more: neither parent admits a reversing self-homeomorphism. This last proof does not require finding the canonical triangulation of either parent. It also illustrates why a metric test is only a rejection test: a candidate cusp reflection need not extend to the interior.

## Verification, credits and limits

[Replay and hashes](data/stage3/REPLAY.md) and the [rational checker receipt](data/stage3/check.json) specify how to reproduce the geometry and arithmetic. The overall classification imports Li's exhaustive census and relies on the indicated exact topology routines, independent Stage 2 replays, and verified SnapPy/Sage intervals. It is not a Lean proof and has no independent human review. [Stage 1](STAGE-1.md) (commit `3db4e1c`, 2026-12-05) and [Stage 2](STAGE-2.md) (same date, internal) are project provenance, not external prior work. This is an internal revision of Stage 2, with no earlier public DOI known or created. OpenAI Responses API, gpt-6.2-sol high performed the campaign's literature, mathematical, coding and writing work; OpenAI Codex (GPT-6) performed the prior independent review. None of these files was published.
