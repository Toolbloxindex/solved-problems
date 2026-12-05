# Stage 16 publication handoff

Task `RDIR-moore-57-actions-16-publish-b55a3f3ac3` · 5 December 2026 UTC. Live readback passed at 2026-12-05T19:56:35Z. PLAN stayed active, ENABLE_SUBMIT was present and STOP was absent at every outward write. Both pinned hashes matched before each write. Window 0 moved from 69.0 to 68.0. [Pinned result](ORDER275-FIVE-NONAFFINE-CHARTS.md) · [Independent NO GAP review](REDTEAM-16.md)

**Exact result.** A faithful `SmallGroup(275,3)` action on a simple undirected `srg(3250,57,0,1)` rotating its order-11 subgroup’s fixed pentagon requires nonaffine central leaf charts in at least five of its ten regular far orbits. The charts use the fixed-point-free complement that rotates the pentagon by one edge and the leaf base with edge labels $t^{\pm2}$. This excludes the rotating subcase with at most four such charts. Actions with five through ten charts, Ishida’s unrestricted action and graph existence remain open. [Tier C classification](PUBLICATION-16.json)

**Priority and edition.** Ishida’s tracker still marks the action open. The focused external literature check found no prior proof of the five-chart bound. Four earlier Tomás Correia project records dated 5 December 2026 supply cited dependencies. The edition uses the S199 readable format with compact S201 references and its own concept DOI `10.5281/zenodo.24873017`. [Tracker](https://yawara.github.io/moore57/orders/275.html) · [Novelty check and dated project records](release-16/novelty.json)

**Verification.** All source hashes passed. The fresh independent moment join matched the archived receipt. The independent review reproduced all 128 normalized spectra, including the branch where one primary replay timed out, and checked all 2,936 indexed placements in the moment tests. Lean 4.33.1 checks two scalar identities. AI use is disclosed for derivation, implementation, exposition, independent review and publication. Human expert verification and an end-to-end Lean proof are pending. [Replay instructions](release-16/REPLAY.md) · [Fresh independent join](release-16/independent-fresh.txt)

**Live release.** Both DOIs resolve and the canonical page appears in the sitemap. The Zenodo, GitHub and website PDFs match SHA-256 `18a3c698c4c62315902ea5b1ff92c079ba9ed0cd474c5fa41e504558bd4b8102`. The Zenodo source archive matches the sealed bytes. The text and PDF carry CC BY 4.0, and the archive and page verify the Apache-2.0 code licence. The GitHub archive commit is `98ba257671f2d60f47817e0df90fcd59df6ab3b2` and the static website commit is `a9848ec9936af039a4973889c68e106e1e54e495`. [GitHub archive](https://github.com/Toolbloxindex/solved-problems/tree/98ba257671f2d60f47817e0df90fcd59df6ab3b2/research/moore-57-order-275-five-nonaffine-charts) · [Live PDF](https://www.tomdco.com/research/moore-57-order-275-five-nonaffine-charts.pdf) · [Release receipt](release-16/release.json) · [Live readback](release-16/readback.json)

**Next rung.** Classify the exactly-five central configurations by endpoint counts in each difference bin. Derive scaled sum equations for the resulting bins before expanding the $C_{11}$ chart values. [Stage 16 evidence](STAGE-16.md)

Publication: PUBLISHED

DOI: 10.5281/zenodo.24873018

URL: https://www.tomdco.com/research/moore-57-order-275-five-nonaffine-charts

Next: CONTINUE
