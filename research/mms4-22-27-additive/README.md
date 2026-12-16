# A 22/27 Maximin Share Guarantee for Four Additive Agents

- **Zenodo v1.0:** [10.5281/zenodo.25292879](https://doi.org/10.5281/zenodo.25292879) (Concept DOI: [10.5281/zenodo.25292878](https://doi.org/10.5281/zenodo.25292878))
- **Research Page:** [tomdco.com/research/mms4-22-27-additive](https://www.tomdco.com/research/mms4-22-27-additive)
- **Classification:** Major Breakthrough (cs.GT / math.CO, v1.0)
- **Preprint PDF SHA-256:** `c213518ee0e6741eb54f297118fcf7e2af53978ddce48d16bc1b0e6682357ea6` (10 pages)
- **Standalone Verifier:** [`verify_mms4_22_27.py`](verify_mms4_22_27.py) (484 lines, Python 3 stdlib `itertools` only, SHA-256 `c4bb182072c44138718fffd3bf407d6d5cbf5f8806b9625fcc68d04334f8c499`)

## Summary

Proves unconditionally that for any four agents with arbitrary nonnegative real additive valuations over any finite set of indivisible goods, there exists a complete allocation granting every agent at least `22/27` of her maximin share (MMS). This surpasses Ghodsi et al.'s 2018 `4/5` barrier by `2/135` and surpasses Correia's Dec 13, 2026 strongly polynomial `13/16` guarantee (Zenodo `25166317`) by `1/432`.

The proof combines ordering and zero-padding, exact `k`-item reductions (`k = 1, 2, 3, 4`), maximal late pair and triple selections preserving at least `8/9` of every remaining agent's original four-agent maximin share in the residual three-agent instance, a completely self-contained pure-integer proof of the three-agent `11/12`-MMS grid lemma (`518` exact exclusions and `36` three-set covers, removing any external MILP dependency), and a four-bag filling round. All `4,080` four-agent LP dual bounds (`154` pairs, `446` direct triples, `3,480` witness-partition triples across all `73,728` labelled placements and `10,434` count tuples / `2,235` survivors) and all `518` three-agent exclusions are checked without floats, true-divisions, or `assert` statements by `verify_mms4_22_27.py`. An explicit tight witness (`v_1 = 19, v_2..v_5 = 11, v_6..v_13 = 3, P = 45, z = 24`) also proves that `22/27` is the sharp ceiling of this linear relaxation under the `11/12` three-agent reduction. The proof establishes existence via finite search rather than polynomial running time.

## Files

- `paper.pdf`: 10-page standalone preprint (`amsart`)
- `paper.tex`: Complete LaTeX source
- `verify_mms4_22_27.py`: Standalone pure-integer verifier (zero floats, zero true-divisions, zero `assert` statements)
- `REPLAY.md`: Deterministic verification commands, digests, timings, and memory bounds
