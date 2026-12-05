# Replay

These commands run from the extracted archive root. The theorem depends on the scalar checks and the written reduction to published geometry. The sample geometry is an application.

```sh
sha256sum --status -c SHA256SUMS
nice -n 10 python3 -I -B code/stage4_rational_check.py
nice -n 10 python3 -I -B code/redteam4_cutoff.py
nice -n 10 sage -python -B code/stage4_bounds.py
```

The first rational program certifies 6,683 cells. The independently written program certifies 892 adaptive cells, using the logarithmic inequality, and checks the comparison with the earlier refined criterion. SageMath 10.10 uses 120-bit MPFI to certify 10,020 cells. All three cover the infinite tail by exact inequalities and the analytic argument in the article. The compact JSON receipts contain the cell counts, bounds, margins and timing information.

The saved workload reports can be summarized with `nice -n 10 python3 -I -B code/stage4_summary.py`. To rerun the geometry, use the software and inputs in [the stage replay](data/stage4/REPLAY.md) and [input acquisition instructions](INPUTS.md). The optional benchmark trusts Li's markings and exceptional lists, verified SnapPy geometry and the pinned Futer–Purcell–Schleimer routines. The paper uses the counts from the verified samples.

To rebuild the article, copy the Zenodo `metadata.json` next to the article `.tex` and `references.bib`, and run `paper-template/build.sh . --render-only`. The metadata records the exact source archive hash. The archive supplies the template snapshot used to build the paper.
