# Version 7 verification files

Unpack `negami-fold30-sources.tar.gz` and check its `SHA256SUMS`. The inner `negami-v7-review.tar.gz` is the exact supplement checked by the independent reviewer. Unpack it separately, verify its internal manifest, and use its `REPLAY.md` for the witness evaluation, symbolic arithmetic, language certificates and structural controls. It contains the growth table and notes on the partial fold-30 checks. The archived Stage 23 note refers to `STRUCTURAL-14.md`, which is supplied beside the inner archive.

`RESULT-v7.md` and `REDTEAM-28.md` preserve the verbatim approved draft and verdict. The draft's reference to pending review records its pre-review state. The independent review tested all 100 witness relations on all 531,441 translation states and rejected 18 altered controls. Its C++ source, runner and output are included. Full branch traversals at fold 30 were outside that replay.

The inherited exclusion below 26 is documented in [Version 6](https://doi.org/10.5281/zenodo.24854580), which includes the fold-24 certificate and its independent AI review. Text and PDF are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Verification code is Apache-2.0 under the included licence.
