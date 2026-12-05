# Stage 7 | No common-fixed-column orthogonal triple of order ten

2026-12-05 UTC · RDIR-order-10-mols-7-stage-1c0804c3ae

Result: COMMON-FIXED-COLUMN.md

Tier: C

Tier-Evidence: {"status_before":"open_problem","scope":"special_case","basis":"special_case","evidence":"An order-ten Latin square and two independently symbol-relabelled column copies whose maps fix a common column cannot be pairwise orthogonal, a special case of Jäger et al., Question 14, https://doi.org/10.37236/9049.","prior_proof":false,"narrower_formal_statement":true,"claim_note":"The theorem assumes two column-copy isotopisms that fix every row and a common column. Question 14 allows other isotopisms at every prefix."}

**Exact result.** Let $L$ be an order-ten Latin square and let $P,Q$ be column permutations fixing a common column. Then $L,LP,LQ$ cannot be pairwise orthogonal, even after independent symbol relabeling. Together with the unique-fixed-column condition for each comparison, this forces three distinct fixed columns for $P,Q,QP^{-1}$ in any orthogonal triple of column copies. The broader stepwise co-isotopic and unrestricted existence questions remain open. [Theorem and proof](COMMON-FIXED-COLUMN.md) · [Published problem, Question 14](https://doi.org/10.37236/9049)

**Search and coverage.** Stage 6 forces a primitive nonsolvable action on the other nine columns. The two comparison obstructions remove the cycle types $3+3+3$ and $2+2+2+3$ there. The first inventory covered four of the six surviving types. The corrected inventory added $3+6$ and $2+3+4$, retained the original case IDs, and ran an additional 36-case pilot. The completed coverage comprises 14,227 ordered conjugacy classes and 2,518 classes after reordering the three squares. Coverage was also checked in reverse by expanding all representatives in the six labelled slices, deriving the comparison types independently from the two exclusions and proving every omitted admissible pair in those slices nonprimitive. [Inventory](data/stage7/expanded-rebuilt.log) · [Independent inventory](data/stage7/expanded-check.log) · [Inputs](data/stage7/expanded.tsv)

**Verification.** All **2,518** trees passed full replay, totaling **231,454,421** nodes and **462,908,842** tree bytes. The largest tree had 335,096 nodes and the deepest paths selected four rows including the fixed row. The 500,000-node cap was never reached. Stage 4's verifier checked the first 640 trees. The indexed variant checked the remaining 1,878. Five trees from the latter run, including its deepest case, also passed the original verifier with identical depth counts. A separately implemented search reproduced five pilot exclusions by checking the three original overlays. Positive controls of orders four and eight passed direct overlay checks. The order-eight example has a primitive perfect group of order 168 on the seven moved columns. Both checkers distinguished witness traces, incomplete trees and malformed trees from complete exclusions. [Coverage and counts](data/stage7/final-coverage.log) · [Direct-overlay checks](data/stage7/direct/) · [Verifier comparisons and controls](data/stage7/verifier-controls.log) · [Order-eight control](data/stage7/primitive8.log) · [SHA-256 manifest](data/stage7/SHA256SUMS)

**Novelty check.** Jäger et al. use a common fixed column in their finite-field construction and pose the broader stepwise question for order ten. Weisner's Fig. 2 gives a column-permuted orthogonal pair. Jäger et al.'s transitivity deduction from McKay–Meynert–Myrvold covers order-three comparisons, and Wanless's Theorem 8 covers the earlier commuting power case $Q=P^2$ with $P$ of type $(1,9)$. The Gill–Wanless relation exclusions, Bright–Keita–Stevens subsquare analysis, and Keita–Shapiro cell-transitive bound require additional hypotheses. The bounded search of the literature and posted answers found no external proof of the complete common-fixed-column result. The exact restriction meets tier C under §2. The project’s 5 December 2026 Stage 4, 5 and 6 results supply dependencies. Their local handoffs report no stage-specific DOI, and the proposed theorem has its own scope. [Jäger et al., §§6.2, 7](https://arxiv.org/pdf/1910.02950v3#page=27) · [Weisner](https://doi.org/10.4153/CMB-1963-009-0) · [Wanless](https://doi.org/10.1006/eujc.2001.0518) · [Gill–Wanless](https://arxiv.org/html/2204.10996) · [Bright, Keita and Stevens](https://doi.org/10.37236/13960) · [Keita–Shapiro](https://arxiv.org/html/2601.22205v2) · [Previous review](REDTEAM-6.md) · [Version readback](PUBLISH-6.md)

**Provenance and limits.** GPT-6 Codex performed the literature work, proof reduction, inventory, implementation, replay and exposition. The work reuses the Stage 4 exact-cover encoding and the Stage 5 red-team original-overlay program. The runs used GCC 15.2.0 and CPython 3.14.4 on an Intel Core i5-10400 at niceness 10. Five concurrent solver or verifier jobs plus the supervisor fit the six-process limit. The durable run receipts record 9,241.79 combined worker wall seconds across about 40 minutes elapsed from the start of the session. The research base was `02c9417`. The shared meter moved from 94.0 to 92.0. Human expert review and Lean verification remain outstanding.

**Recommendation.** REQUEST_REDTEAM for the six-type coverage, the common-column reduction and the complete certificate set. The demonstrated next rung is a bounded inventory and pilot with the three pairwise equality columns distinct. The same row exact-cover model and comparison exclusions apply. Its case count and running time remain to be measured.

## Replay

Run from the campaign directory. Each row of the run receipts binds one completed tree to its comparison file. The original checker can replay every tree independently of the indexed search and checker.

```sh
nice -n 10 sha256sum --quiet -c data/stage7/SHA256SUMS
nice -n 10 python3 -IB code/stage7_check_inventory.py data/stage7/expanded.tsv
nice -n 10 python3 -IB code/stage7_check_results.py data/stage7 pilot sweep expanded-pilot expanded-pilot-resume extended-sweep --inventory expanded.tsv --require-all
nice -n 10 g++ -std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic code/stage4_verify.cpp -o data/stage7/verify
nice -n 10 python3 -IB - <<'PY'
import json
from pathlib import Path
import subprocess
root = Path('data/stage7')
for run in ('pilot', 'sweep', 'expanded-pilot', 'expanded-pilot-resume', 'extended-sweep'):
    with (root / f'{run}.jsonl').open() as receipts:
        for receipt in receipts:
            record = json.loads(receipt)
            assert record['outcome'] == 'excluded'
            case = record['case']
            subprocess.run([root / 'verify', 'full', root / run / f'{case}.maps',
                            root / run / f'{case}.tree'], check=True)
PY
```
