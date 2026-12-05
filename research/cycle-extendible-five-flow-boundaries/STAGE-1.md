# Stage 1 · Tutte’s 5-flow conjecture

The conjecture remains open. Seymour’s universal integer bound is 6. A smallest counterexample would be a cyclically 6-edge-connected cubic snark of oddness at least 6 and girth at least 12. The latter bound is Korcsok’s Theorem 2.10 (2015). Kochol’s 2010 journal theorem gives 11. The 2024–2026 search located no proof of girth at least 13. [Literature map](LITERATURE.md)

**Exact obstacle.** Let the patch be a shortest 12-cycle. For each of the six pair distances, join the selected external terminals and put the remaining ten around a cycle in their original order. Each replacement is smaller and bridgeless in the smallest-counterexample class. None passes Kochol’s dihedrally averaged rational partition-span test. All six union matrices have rank 6,226 modulo 2, which lower-bounds their rational ranks. The cycle matrix has only 5,697 rows. This proves a rational rank gap of at least 529 for each replacement. Fixed-boundary transfer also fails for all six pair distances and all 10,395 perfect-matching replacements. These results concern the reduction criteria and leave the girth bound at 12. The 2016 abstract reports trials on cycles up to length 15 without giving this six-distance comparison. [Proof and scope](REPORT.md)

**Verification.** Reproduced Kochol’s published 5-cycle reduction over the rationals, with ranks 11 and 11. A separate checker verified an 11-by-11 determinant of 1, the 5,697 cycle-row upper bound by Burnside’s lemma, and the matching and pair witnesses. The native implementation computes the finite-field lower bounds in 156 seconds on one core. [Replay guide](code/README.md)

**Recommendation.** PIVOT to a positivity-aware exterior-count certificate for the 12-cycle. The prototype can supply boundary rows for a Farkas calculation with all six bridgeless replacements. No tier-B graph result is ready for review.

Tier: D

Tier-Evidence: {"status_before":"known_result","scope":"supporting","basis":"known_mathematics","evidence":"The C5 clause of Martin Kochol’s 2006 girth theorem is reproduced; Korcsok’s Table 2.2 records the identical exact rank comparison.","prior_proof":true,"different_proof":false,"prior_proof_source":{"url":"https://doi.org/10.1007/s00493-006-0006-1","authors":["Martin Kochol"],"locator":"Main theorem (girth at least 9 for a smallest counterexample), C5 counting argument; exact ranks independently reconstructed in Korcsok 2015, Theorem 2.5 and Table 2.2."}}

Verification is machine-only. OpenAI Codex (GPT-6) performed the literature search, computation and write-up on 2026-12-05 UTC. The shared meter moved from 95 to 94 points.
