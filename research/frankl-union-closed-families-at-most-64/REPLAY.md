# Replay for the 64-member union-closed-family bound

The companion certificate archive holds seven DIMACS CNF and textual LRAT pairs. The written proof explains why a counterexample must give a model for at least one of the finite configurations. Independent AI review covered that reduction. Certificate acceptance establishes unsatisfiability of the emitted CNFs. Assurance for the full theorem is machine-reviewed only.

Run these commands at the root of the extracted certificate archive with Python 3.14, a C compiler, Bash and GNU coreutils.

```sh
sha256sum -c SHA256SUMS
bash replay.sh
```

The script compiles the bundled MIT-licensed C checker and regenerates all seven local CNFs before replaying their corresponding certificates. No solver rerun is needed. It also checks the small mask and count subclaims.

For the 28 tagged Table 1 cases used in the deletion transfer, obtain Peng's exact archive from his [20 November 2026 version DOI](https://doi.org/10.5281/zenodo.24386036). The recorded filenames and checksums are in `peng-files.json`. Extract the eight deposited parts into the same empty destination to recover the `union-closed-62` directory. From it, use the Python dependencies named in the independent review, then run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 verify_all.py`. The deposited verifier regenerates the induction formulas, compares them with the artifact and checks binary LRAT. The independent review also used Peng's second checker on all 77 binary LRATs. Its command and tool hashes are in the source archive's `data/redteam6` evidence.

The December 5, 2026 campaign computations and independent review used OpenAI Responses API, GPT-6.2 Sol with high reasoning. OpenAI Codex prepared the release and portable replay. The article and project text are CC BY 4.0, and original code is Apache-2.0. The redistributed C checker retains the MIT licence in `third_party/drat-trim/LICENSE`. External Peng data are obtained from the cited repository under its own terms.
