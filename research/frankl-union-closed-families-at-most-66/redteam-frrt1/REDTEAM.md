# FRRT1 — Independent review of the 64-member Frankl bound

**Verdict — NO GAP. High confidence in the computer-assisted theorem. Moderate confidence in literature coverage through 5 December 2026.**

The weakest link is the handwritten path from a rank-13 counterexample to the six shadow formulas in Appendices B–C, especially choosing representatives that are maximal in the full family and re-anchoring at the third degree-31 point. The LRAT proofs certify the emitted CNFs. Those two steps and the other lifting conditions still rely on the written combinatorics. I checked them against the generators and found no dropped case. This was an independent machine review. The hand reductions and the inherited twelve-element result were reviewed as mathematical arguments and published dependencies, respectively.

## Baseline and priority

| Source | Unrestricted member-count consequence |
|---|---|
| Roberts–Simpson (2010), building on Lo Faro | If the minimum union size of any counterexample is (q), every counterexample has at least (4q-1) members. With the then-used (qge12), this excludes sizes through 46. [AJC paper](https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf) |
| Twelve-element proof and the survey | With (qge13), the same inequality gives at least 51 members in a counterexample. **50** is the strongest journal-literature unrestricted bound I located. Vučković–Živković, Theorem 2 and Corollary 3, state the two thresholds separately. [Primary paper](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf) · [Bruhn–Schaudt, Corollary 19](https://arxiv.org/abs/1309.3297) |
| Bhattacharjee–Bhattacharya (25 October 2026) | Public computer-assisted preprint claiming **54**, with DRAT and LRAT evidence for the 51- and 53-member cases. Peng starts from 50 and supplies his own path. [Version DOI](https://doi.org/10.5281/zenodo.23645724) |
| Yancheng Jason Peng (20 November 2026) | Public computer-assisted preprint proving **62** in Theorem 1.1, the strongest earlier unrestricted finite cutoff I found. Section 9 expressly leaves 63 unfinished. The version and latest-version endpoints both identify record 24386036. I found no journal publication for this result by the cutoff. [Version DOI](https://doi.org/10.5281/zenodo.24386036) |

Yining Hu (2023) gives an alternative proof of the minimum-counterexample inequality and results in terms of ground size and frequency. Pulaj's triple thresholds and Pulaj–Wood's 2024-online/2025-print (FC(k,n)) concern forcing configurations inside a larger family. A count of (k)-sets in such a configuration gives no unrestricted cutoff on the total member count. Pulaj–Raymond–Theis use a related optimization problem to state other conjectures. [Hu](https://www.sciencedirect.com/science/article/pii/S0012365X23001164) · [Pulaj](https://arxiv.org/abs/1903.02317) · [Pulaj–Wood](https://arxiv.org/abs/2301.01331v2) · [Pulaj–Raymond–Theis](https://arxiv.org/abs/1512.00083)

**Peng is a credible baseline.** Theorem 1.1 uses precisely the required weak-half threshold for nontrivial families of distinct finite sets, with the empty member allowed. Sections 4–8 start from the twelve-element theorem and exclude successive odd sizes (51,53,55,57,59,61). Even sizes follow by minimal-member deletion. I checked the proof flow, recomputed the Section 7 four-cube enumeration and the Section 8 tagged counts, checked the publisher's MD5s on eight archive parts and the PDF, then built Peng's second checker and replayed all 77 binary LRATs directly against the deposited DIMACS files. The live Peng PDF SHA-256 matched the local PDF. The prior review also regenerated Peng's 77 formulas and matched the induction JSON. This pass did not rerun his full PySAT/SciPy regeneration or redo Vučković–Živković's 33 local configurations. [Peng, §§2–9](https://doi.org/10.5281/zenodo.24386036) · [Twelve-element theorem](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf)

For 64 members the largest counterexample degree is 31. Deleting any inclusion-minimal member preserves union-closure since a union of surviving sets equal to the deleted member would require a surviving proper subset of it. The resulting 63 distinct members have nonempty union and degrees at most 31, so they would fail the 63-member statement as well. **Only 63 needs new work** given Peng through 62. The same deletion applied at size 63 forces a smallest counterexample to have maximum degree exactly 31.

## The 63-member case

I used the version-1.0 PDF and corresponding certificate archive. Their live SHA-256 hashes matched the local artifacts. [Correia version DOI](https://doi.org/10.5281/zenodo.24869125)

1. **Normalize and bound rank (Appendix A.1).** Replacing a minimal member with ∅, if needed, keeps 63 members and cannot increase a degree. Identifying equal nonzero incidence columns preserves both the distinct rows and their unions. In the normalized counterexample (F), Peng supplies at least three degree-31 points and the staircase of distinct avoiding tops (A_x) plus the full union. Choose a degree-31 anchor (t) maximizing (b=Delta(F_{-t})), then promote an attaining coordinate (p) to a full maximal point. With rank (d) and pair co-degree (j), the bounds are (13le dle16), (16le ble32-d), (d-1le jle31-b). When (b=16), any second degree-31 point gives two rank-five avoiding families. Their 00 layer embeds into a four-cube, forcing co-degree 15 and both private projections to fill the four-cube. Cross-unions force 16 common rows where only 15 are available.
2. **Remove saturated cases (A.2).** For (j=d-1) the common layer consists of staircase rows. A maximal third coordinate meeting at least eight of the 13–15 untagged rows gives an avoiding family whose two private layers have total size at least 24 and whose single common row is its top. A variable coordinate on the smaller private layer is present throughout the larger. If the sizes are both 12, use Renaud's bound seven on the smaller layer. If the larger size is at least 13, the usual majority bound suffices. Both violate cap 19. I checked Renaud's indexing against the paper: the column counts nonempty members, so use column 11 at size 12 and columns 12–14 at sizes 13–15. [Renaud, §4, p. 282](https://doi.org/10.1017/S1446788700034236)
3. **Enumerate and transfer (A.3–A.4).** For a third degree-31 point (z), (H=F_{-z}) has 32 rows, cap (b), rank at most seven or eight at caps 17 and 18, respectively. The cap-18 rank bound uses the top-fibre lemma to preserve rank while shrinking to 31. The four-layer count filters follow from closure, the staircase, the two distinct tag columns when both private layers are nonempty, and the co-degree inequalities. For the potentially delicate (e=3) rectangle bound, the preimages of the two proper common rows have disjoint rectangles when both singleton types occur. If their union is also a rectangle, the rectangles share one factor. The three types then have identical restrictions on one side and can add at most two to the combined restriction count. I recomputed Peng's 28 unique tag cases and transferred by adding back one member to the three eligible layers, allowing a tag swap. Equivalently, one can delete an eligible layer-minimal row of the candidate without creating a missing union or an empty tag column. The sole surviving ((13,17,13)) tuple has one empty private layer but two distinct nonempty tag columns, so its special CNF still applies.
4. **Eliminate cap 17 (B–C).** The remaining cap-17 tuples have exactly three common rows in (H), so all full nonstaircase common rows avoid (z). This holds for every eligible (z). Rank five would make all 32 masks of the cube occur, including eight in the common layer. This contradicts the tagged counts. Rank six is refuted by the one shadow certificate. For the remaining rank seven, the common non-top rows (E_1,E_2) either miss different single columns or miss nested sets of one and two columns. For the nested case, a selected mask carrying the deeper missing coordinate without the other would force a fourth common row under union. The deeper coordinate is therefore strictly dominated in (H). Re-anchoring is valid here: rank seven makes cap 16 impossible by Peng's Theorem 1.3, so (z) attains avoidance maximum 17. Its degree-31 partner must be a tag, because any other such partner misses both (E_i), and the only possible nonzero column doing so is the strictly dominated column. Thus the large private layer has size 14. The small private layer varies only on the two holes. Its size is at most 3 or 4 by shape. The size-2 agreement-family argument in (F_{-p}) uses Peng's (g(28)=16) and two additional staircase rows outside the agreement family, exceeding cap 17. The possible sizes are (0,1,3) for the comparable shape and (0,1,3,4) for the incomparable shape. The two holes can be exchanged in the incomparable shape to place a frequent hole on the designated label. In the comparable shape the frequency requirement is disjunctive. The five CNFs cover these choices.
5. **Finish cap 18 (PDF §§3.2–3.3).** The remaining rank-13 case has full four-layer sizes (14,18,18,13). Pick a third maximal coordinate (v) occurring in at least eight untagged rows. The avoiding family has at most six untagged rows. Its common layer contains its top and possibly the sole nonstaircase common row (E). If it contains only its top, the two private layer sizes satisfy (r+sge25), and a varying coordinate in the smaller layer reaches degree 20. If it contains (E) as well, each projected column missing from (E) has a distinct proper avoiding top above (E). There is only one possible such top, (E) itself. The one missing column is the only possible exception to the cap-four argument. The private-layer bounds then force ((12,12)) at cap 18 and ((12,13)) or ((13,13)) at cap 19. The smaller private layer would have at least twelve members and at most one coordinate of degree over four. In Lemma 2, the exceptional coordinate's present fibre has seven or eight rows and projects injectively to a three-cube by Peng's staircase bound. Any row in the absent fibre is forced to agree on columns that agree in the present fibre, by joining with a present row missing those columns. Columns with present degree four have no capacity left. This proves the claimed upper bound ten. My three-cube enumeration gave the stronger local estimate of at most one compatible absent row.

| Appendix A triple ((d,b,j)) | Before transfer | After transfer and observed (e) |
|---|---:|---|
| ((13,17,13)) | 38 | 1, exactly ((15,15,0,2)) |
| ((13,17,14)) | 61 | 43, all (e=3) |
| ((13,18,13)) | 51 | 44, all (e=2) |
| ((14,17,14)) | 18 | 0 |

## Certificate checks and remaining trust

The released archive SHA-256 is `e173a2db816f397add87cd685db84c73dc2ca0dc82b2e542bc1268addcbaa2d7`. The paper PDF SHA-256 is `17b3433029395b4a1012cd0a7cc145adc9b18adbfb162ad46d2e92b0e50930f7`. I checked the archive manifest, ran the portable replay in scratch space and observed byte-for-byte regeneration of all seven CNFs and `VERIFIED` on all seven proofs. The accompanying source archive contains the previous review logs. The wording in PDF §4 places those logs in “the local archive” in a paragraph about the certificate archive. They are in the separate source archive. Appendix A.4 names a DRAT intermediate. The distributed proof for that leaf is textual LRAT, which is sufficient for replay. [Version DOI and artifacts](https://doi.org/10.5281/zenodo.24869125)

The first formula has one variable per ground mask with closure and exact layer cardinalities. The other six use selected masks on (H), a one-hot projection for each omitted-view staircase row, and unary multiplicities for the nonstaircase rows on the (z)-side. For the embedding into each applicable formula, I checked that choosing full maximal representatives of locally maximal columns preserves the selected (H) masks and their degrees. Any representative above the chosen column upstairs has the same restriction on (H), by local maximality. There are exactly (12-k) remaining free bits at rank (k) because the (z) bit is fixed, so the multiplicity constraint is (2^{12-k}), including staircase rows. Mixed and within-side union-support clauses only require necessary image support. The covering inequalities use a union row missing two full maximal points, which cannot be a staircase row, and the already established absence of nonstaircase 11 rows on the (z)-side. In coupled mode, the (F_{-t}) and (F_{-p}) cap 17 constraints follow from the maximum over degree-31 anchors. The partner clauses are satisfied by the cap-reaching tag. Degree ordering and ordering unrepresented staircase slots only rename interchangeable labels. A fully independent implementation of these shadow CNF generators would further reduce reliance on the published code.

I also wrote a separate DIMACS/text LRAT verifier, assigning input clause IDs in DIMACS order, checking positive-hint unit propagation, comparing RAT blocks with the live opposing-pivot occurrences and requiring a derived empty clause. It accepted all seven pairs. Removing the empty-clause step and substituting a nonexistent antecedent each produced a rejection in a rank-six proof. The counts below are the number of additions checked by ordinary reverse unit propagation (RUP) or the RAT path, including any vacuous RAT steps.

| Leaf | RUP | RAT |
|---|---:|---:|
| Initial ((13,17,13)) | 167804 | 2251 |
| Rank-six cap 17 | 3071 | 1032 |
| Rank-seven comparable | 4550 | 1368 |
| Rank-seven incomparable, (r=0) | 7302 | 639 |
| Rank-seven incomparable, (r=1) | 5342 | 1070 |
| Rank-seven incomparable, (r=3) | 24397 | 2909 |
| Rank-seven incomparable, (r=4) | 9854 | 1100 |

Independent enumeration also tested Peng's (59)-member residual four-cube pairs. For ((s,|P_1|)=(14,0),(14,1),(15,0)), respectively 1,012, 2,222 and 505 pairs of union-closed masks met the size/empty constraints before the degree and mixed-union checks. Zero survived in each case.

## Literature through 5 December 2026

I found **no independent, credible public unrestricted member-count theorem at 63, 64 or higher** apart from the audited 64 result. The public complete-proof claims need separate treatment. Demontis's 2024 manuscript claims weak half for every empty-set-free family. If valid, it would imply the full conjecture: for a counterexample of size \(N\ge2\) containing ∅, take the family of unions of one member from each of two disjoint copies and remove its unique empty member. Every degree is at most \(N(N-1)/2 < (N^2-1)/2\). The manuscript's proof has an unsupported inference on p. 8. Theorem 5 fixes a specific pair \(Y\) and invokes Theorem 4 to obtain a suitable quasiminimal coordinate for that pair. Theorem 4 as stated supplies an existential coordinate with a conditional conclusion when a quasiminimal pair exists for it. It gives no such coordinate for the prescribed pair. Later research continues to treat the general conjecture as open. An indexed August 2026 social post was inaccessible in this review, so I could not verify its proof or scope directly. The aiXiv problem index also labels September item 2609.02352 a resolution, but the actual manuscript is about Morris's (FC(k,n)) asymptotics. [Demontis manuscript](https://arxiv.org/abs/2405.03731) · [August announcement link](https://x.com/Charifhol/status/2092772965385412900) · [September manuscript deposit](https://zenodo.org/records/22702735)

The 2024–2026 leads I followed include Das–Wu's later frequency ranks, Jafari's prescribed subconfigurations, the journal graph reformulation, height bounds by Tian and Rehwaldt, Rehwaldt's coatomistic restriction, and the December frequency preprint at strictly over 38.50905%. The last percentage guarantees only at least 25 occurrences at sizes 63 and 64, versus the 32 needed. The other claims restrict structure or address different parameters. [Das–Wu](https://arxiv.org/abs/2412.03862) · [Jafari](https://arxiv.org/abs/2609.11358) · [Graph result](https://dmtcs.episciences.org/en/articles/14730) · [Tian](https://arxiv.org/abs/2608.25147) · [Rehwaldt](https://doi.org/10.5281/zenodo.24642724) · [December frequency preprint](https://aixiv.online/abs/2612.01716)

Coverage included general web searches for variants of “at most” and “counterexample” paired with “63/64/65/66 sets/members,” direct version records on Zenodo, a targeted arXiv API query on Frankl or union-closed titles and those exact member-count phrases (zero entries), and ranked Crossref and OpenAlex searches (30 hits each, screened). The broad Zenodo title search returned HTTP 400. Direct record lookups and web-indexed Zenodo searches worked. The negative search result cannot resolve the status of an unindexed manuscript or an inaccessible social claim.

## Reproduction code

Extract the released certificate archive into a scratch directory. The checks below use Python 3 and the standard library. Run without `-O`, since the validation uses assertions. Save the blocks as `counts.py` and `check_text.py`, respectively.

```sh
python3 -I counts.py /path/to/extracted/archive
find /path/to/extracted/archive/data -name '*.lrat' -exec python3 -I check_text.py {} +
```

```python
"""Recompute the finite numerical reductions from the two papers."""
from itertools import combinations, product
from pathlib import Path
import sys


def tagged_counts(total, cap, rank, b, j, projected_rank, lower):
    for e, r, s in product(range(1, j - rank + 3),
                           range(cap - j + 1), range(b + 1)):
        g = total - cap - r - s - e
        if not 1 <= g <= total - cap - b or b < e + max(r, s):
            continue
        if min(2*(r+e), 2*(s+e) + cap - b - j) < 5:
            continue
        if b + j == cap and s < r:
            continue
        if r and s:
            overlap = (0, 0, 1, 2)[e]
            if (r-1).bit_length() + (s-1).bit_length() + 2 - overlap > projected_rank:
                continue
            if e == 1:
                possible_00 = [b-r-s-1]
                for small, big, other_degree in ((r, s, b+j), (s, r, cap)):
                    if small < 2:
                        continue
                    if 2*(big+rank-1) > cap + other_degree - 5 or big+2 > b:
                        break
                    possible_00.append(b-big-2)
                    if lower and b < big+1+lower[small]:
                        break
                else:
                    if not lower or max(possible_00) >= lower[g]:
                        yield g, r, s, e
                continue
        yield g, r, s, e


def audit_counts(root):
    # For 61 all e are <=2. The table for 63 uses Renaud's
    # nonempty-member column indexed at family size minus one.
    renaud = (0, 0, 1, 2, 2, 3, 4, 4, 4, 5, 6, 7, 7, 8, 8, 8, 8, 9, 10)
    incoming = ((13,17,12,7), (13,17,13,7), (13,18,12,8), (14,17,13,7))
    by_cap = {17:set(), 18:set()}
    for (d,b,j,k), expected in zip(incoming, (6,18,6,1)):
        cells = set(tagged_counts(61,30,d,b,j,k,()))
        assert len(cells) == expected
        by_cap[b].update(cells)
    assert [len(by_cap[b]) for b in (17,18)] == [22,6]
    print('Peng Table 1: 6, 18, 6, 1; union sizes 22 and 6')
    original = [(d,b,j) for d in range(13,17) for b in range(17,33-d)
                for j in range(d-1,32-b)]
    saturated = [q for q in original if q[2] == q[0]-1]
    assert len(saturated) == 6
    for d,b,j in sorted(set(original) - set(saturated)):
        before = set(tagged_counts(63,31,d,b,j,{17:7,18:8}[b],renaud))
        # Reverse direction: build each possible predecessor by adding back
        # one member in an eligible layer, with and without a tag swap.
        predecessors = set()
        for g,r,s,e in by_cap[b]:
            for rs, ss in ((r,s),(s,r)):
                for column in range(3):
                    row = [g,rs,ss,e]
                    row[column] += 1
                    predecessors.add(tuple(row))
        after = before - predecessors
        print((d,b,j),len(before),len(after),sorted({q[3] for q in after}))
        if (d,b,j) == (14,17,14):
            assert not after
            continue
        subdir = 'after-transfer' if j == 13 and b == 17 else 'final'
        path = root / 'data/stage3' / subdir / f'{d}-{b}-{j}.cells'
        deposited = {tuple(map(int, row.split(','))) for row in path.read_text().splitlines()}
        assert after == deposited
        if (d,b,j) == (13,17,14):
            assert {q for q in after if q[2]==14 and q[1] in (0,1,3,4)} == {
                (15-r,r,14,3) for r in (0,1,3,4)
            }


def audit_peng_59():
    masks = tuple(range(16))
    def families(size):
        for rows in combinations(masks, size):
            if all(a|b in rows for a,b in combinations(rows, 2)):
                yield rows

    for s in (14,15):
        for p1 in range(16-s):
            p0s = [rows for rows in families(27-s-p1) if 0 in rows]
            qs = list(families(s))
            candidates = len(p0s)*len(qs)
            surviving = 0
            for left,right in product(p0s,qs):
                counts = [sum(bool(x & bit) for x in left+right)
                          for bit in (1,2,4,8)]
                if max(counts)+3+p1 <= 17 and all(x|y in right for x,y in product(left,right)):
                    surviving += 1
            print(f'Peng 59: s={s}, |P1|={p1}, pairs={candidates}, survivors={surviving}')
            assert surviving == 0


def audit_cap_four():
    all_masks = tuple(range(8))
    present_options = []
    compatible = []
    for size in (7,8):
        for rows in combinations(all_masks, size):
            if any(x|y not in rows for x,y in combinations(rows,2)):
                continue
            degrees = [sum(bool(row & bit) for row in rows) for bit in (1,2,4)]
            if max(degrees) > 4:
                continue
            present_options.append(rows)
            largest = 0
            for absent_size in range(9):
                for absent in combinations(all_masks, absent_size):
                    if any(x|y not in absent for x,y in combinations(absent,2)):
                        continue
                    if any(x|y not in rows for x,y in product(absent,rows)):
                        continue
                    if max(d+sum(bool(row & bit) for row in absent)
                           for d,bit in zip(degrees,(1,2,4))) <= 4:
                        largest = absent_size
            compatible.append(largest)
    assert len(present_options) == 5 and max(compatible) == 1
    print('Cap four: five present fibres, largest compatible absent fibre = 1')


def audit_final_layers():
    single = [(r,s) for r in range(1,19) for s in range(r,19) if r+s >= 25]
    assert min(s+1+(r+1)//2 for r,s in single) == 20
    lower = (0,0,1,2,2,3,4)
    for cap in (18,19):
        keep = []
        for s in range(8,cap-1):
            for r in range(8,s+1):
                if r+s < cap+6:
                    continue
                limit = cap-s-2
                if s == cap-6 or limit >= lower[min(6,(r+1)//2)]:
                    keep.append((r,s))
        assert keep == ([(12,12)] if cap == 18 else [(12,13),(13,13)])
        print(f'Cap {cap}: final private sizes {keep}')


if __name__ == '__main__':
    audit_counts(Path(sys.argv[1]))
    audit_peng_59()
    audit_cap_four()
    audit_final_layers()
```

```python
"""Check the released DIMACS/text LRAT pairs independently, including RAT."""
import sys
from collections import defaultdict
from pathlib import Path


def check(cnf, proof):
    database, occurs = {}, defaultdict(set)

    def add(index, clause):
        assert index not in database
        database[index] = clause
        for literal in clause:
            occurs[literal].add(index)

    def propagate(assigned, hints):
        for hint in hints:
            clause = database[hint]
            if any(lit in assigned for lit in clause):
                # An already satisfied hint adds no information.
                continue
            free = {lit for lit in clause if -lit not in assigned}
            if not free:
                return True
            assert len(free) == 1, (hint, free)
            assigned.update(free)
        return False

    with cnf.open() as input_file:
        kind, form, variables, count = input_file.readline().split()
        assert (kind, form) == ('p', 'cnf')
        for index, row in enumerate(input_file, 1):
            values = list(map(int, row.split()))
            assert values[-1] == 0 and all(0 < abs(x) <= int(variables) for x in values[:-1])
            add(index, tuple(dict.fromkeys(values[:-1])))
    assert len(database) == int(count)
    last = len(database)
    rup = rat = 0
    derived_empty = False
    with proof.open() as steps:
        for line, step in enumerate(steps, 1):
            fields = step.split()
            index = int(fields[0])
            assert index >= last, (line, index, last)
            if fields[1] == 'd':
                ids = list(map(int, fields[2:]))
                assert ids[-1] == 0
                for dead in ids[:-1]:
                    for lit in database.pop(dead, ()):
                        occurs[lit].remove(dead)
                continue
            assert index > last and not derived_empty
            last = index
            entries = list(map(int, fields[1:]))
            end = entries.index(0)
            clause, hints = entries[:end], entries[end + 1:-1]
            assert entries[-1] == 0 and 0 not in hints
            assigned = set(-lit for lit in clause)
            pieces = {}
            primary = []
            block = primary
            for hint in hints:
                if hint < 0:
                    assert -hint not in pieces
                    block = pieces[-hint] = []
                else:
                    block.append(hint)
            if assigned.intersection(clause) or propagate(assigned, primary):
                rup += 1
            else:
                assert clause, (line, index)
                pivot = clause[0]
                candidates = occurs[-pivot]
                assert pieces.keys() <= candidates
                for candidate in candidates:
                    extension = {-lit for lit in database[candidate] if lit != -pivot}
                    if any(-lit in assigned or -lit in extension for lit in extension):
                        continue
                    assert candidate in pieces, (line, index, candidate)
                    assert propagate(assigned | extension, pieces[candidate]), (line, index, candidate)
                rat += 1
            add(index, tuple(dict.fromkeys(clause)))
            derived_empty = not clause
    assert derived_empty
    return rup, rat


if __name__ == '__main__':
    for argument in sys.argv[1:]:
        proof = Path(argument)
        print(proof, check(proof.with_suffix('.cnf'), proof), flush=True)
```
