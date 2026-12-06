# Exact verification of the eleven-point Heilbronn value

The computation excludes every placement with all ordinary triangle areas greater than 1/27. The separate attaining calculation tests the 165 triples of Michael Goldberg's rational placement. The maximum minimum area is 1/27.

## Inputs and requirements

Extract the certificate archive and run from its root. Verify the archive SHA-256 printed in the paper and run `sha256sum -c SHA256SUMS`. The checker was run on Linux x86-64 with an Intel Core i5-10400, GCC 15.2.0 and Python 3.14.4. Use a C++20 compiler with signed 128-bit integer support, Python 3 and `patch`. Obtain `ESM_2_OnlineResource2_code_and_certificates.zip` from [Zhekai Shen, Verification software and certificates, Online Resource 2, `OnlineResource2/supplement/rigid_shells/bases.json`](https://doi.org/10.5281/zenodo.24464829). The shell script checks its registered MD5 before using the basis masks. The three built variants use `AUDIT_CORNERS`.

```sh
nice -n 10 bash build.sh /path/to/ESM_2_OnlineResource2_code_and_certificates.zip
nice -n 10 python3 -IB independent-check.py --duals /path/to/ESM_2_OnlineResource2_code_and_certificates.zip .work/stage8/box_duals_data.h
nice -n 10 python3 -IB replay.py --verify
```

The first exact Python check reconstructs the rational contact identities and confirms 44 duals, 36 feasible signed facets, 2,336 stored coefficients, the bounds 83/2295 and 1268/15, and all 165 determinants. The verification command checks the support-cube partition and both independent journals against the archived outputs of the submitted search. The checked split tree contains 3,682 cut rows of the form `family path axis coordinate`. It covers 3,685 original boxes, with counts F4 240, F5 838 and F6 2,607. Every split covers the full input box by two closed children. The denominator for coordinates is 65,536. The split locations may also be matched to the published `cover_state.json` files. [Christos Panorias v1.1, §§7–8 and the three M4/M5/M6 certificate archives](https://doi.org/10.5281/zenodo.24186293)

## Native replay

```sh
nice -n 10 python3 -IB replay.py --journal replay.tsv --workers 4
```

The driver starts each box from its original bounds. It selects the native build and limits of its successful batch. The C++ process receives the family, doubled-area threshold `2 27`, support depth, local limit, assignment limit, and flags `1 2 2` for coloring, local contraction rounds and the first prefix depth that is contracted. Its single input line contains the original box ID and its scaled intervals in order. The closed flag must be 1, all eight nonnegative integer counters must match, and the unresolved counter must be zero. Four workers share one durable journal. Rerun the same command after interruption. Expect 3,685 reproduced closures. The recorded author runs took about 18,424 native CPU seconds in total.

The supplied independent journals use the native search code. Coverage and terminal checks use separate implementations. The attaining construction comes from the published coordinates and can also be checked by the 165-entry `triangle-areas.tsv`. Human expert and Lean kernel verification remain outstanding. [Michael Goldberg, 1972, pp. 135–144](https://doi.org/10.1080/0025570X.1972.11976214) · [Nathan Sudermann-Merx v3, Appendix B, Table 14](https://arxiv.org/html/2603.11107v3#A2.T14)

## Instrumented replay and independent checks

The second complete replay uses the same search with aborting GCC undefined-behavior and strict bounds checks, C++ library assertions and an alternate exact shoelace corner evaluator for first-pass searches after its 500-row checkpoint. The instrumented journal has 3,685 closures. Its SHA-256 is `cdc4395e4de52c56a1708f8e25b61ff92359e21cf4a4238ee2a6a9921f6fa62c`. All eight counters and the chosen batch agree with the original successful run for each leaf. Five journals preserve the intermediate and complete replays, with rows in the same format as the first replay. The 466-, 500- and 2,733-row prefixes are checked independently. The final chunks closed the remaining cases by 11:53 UTC on 6 December 2026, about 58 minutes after the 500-row checkpoint, on the same host and compiler as above.

```sh
nice -n 10 python3 -IB strict-audit.py
nice -n 10 bash strict-build.sh "$SHEN"
nice -n 10 python3 -IB corner-check.py
head -n 500 instrumented-closures.tsv > original-corner-rows.tsv
nice -n 10 python3 -IB replay.py --native .work/strict \
    --original-prefix-rows original-corner-rows.tsv \
    --journal strict-replay.tsv --workers 4
```

Set `SHEN` to the path of the archive named above. `strict-audit.py` reconstructs all three support cubes independently, validates all journal rows, rejects an omitted leaf in each family, and recomputes 165 ordinary triangle areas against the independent area table. It must report 3,685 strict closures and a minimum of 1/27 attained 28 times. `corner-check.py` exercises 6,452 independently generated boxes and verifies 774 discarded closed slabs. The separate strict native review reproduced all counters in the 15 representative rows in `native-sample.tsv`. The replay command reruns every case from its original intervals. It uses the original corner evaluator for the recorded 500-row prefix and the alternate evaluator for later prefix-variant cases. The pair and dual variants have the original evaluator throughout. Compare the rows by family and box ID because workers may complete in a different order.
