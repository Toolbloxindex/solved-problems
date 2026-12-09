# Replay the finite checks

The proof in the paper is symbolic. These computations cross-check examples using exact rational and integer arithmetic. The archived runs used Python 3.14.4 on an Intel Core i5-10400.

From this archive's root, verify the files, run the degree checks and compare the output to the archived log.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/check_degrees.py > degree-check-current.txt
diff -u data/degree-check.txt degree-check-current.txt
```

This replays 16 full polynomial comparisons of the degree controls, seven ordinary Jones polynomial comparisons to Knot Atlas, 46 comparisons of archived degree logs, and checks the archived degrees and constant residues for colors 1 through 12 of the pretzel knot with twists −3, 2 and 5. Knot Atlas credits Thomas Gittings for the braid representations. [The ten-crossing knot table](https://katlas.org/wiki/Knot_table_-_ten_crossings).

For the surface checks, obtain Nathan M. Dunfield's public-domain checkout at commit `252b55a2ec7f1cc5874416624b01b24ba7299d37`. Its implementation is a separate dependency. [Public-domain repository](https://github.com/NathanDunfield/montesinos/tree/252b55a2ec7f1cc5874416624b01b24ba7299d37).

```sh
nice -n 10 python3 -B code/check_surfaces.py PATH_TO_PINNED_CHECKOUT/montesinos_bdry.py > surfaces-current.tsv
cmp data/mixed-pretzel-check.tsv surfaces-current.tsv
```

The output records 106 parameter triples and reports the unique nonintegral slope, sheet count, Euler characteristic and ratio. For a fresh exact degree calculation use `nice -n 10 python3 -B code/degree_window.py 10_125 --colors 1 2 3 4 5 6 7 8 9 10 11 12`. The output is JSON Lines with degrees, endpoint coefficients and run metrics. The full-polynomial JSON Lines record also gives a SHA-256 digest of the sorted exponent and coefficient pairs.

OpenAI Codex (GPT-6, December 2026) wrote and ran the finite verification. Gemini 4 Neon independently reviewed the proof and ran separate computations. The independent review's scratch code is unavailable in this archive. Human specialist review and Lean kernel verification remain outstanding.

Original code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt). Article text and this documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
