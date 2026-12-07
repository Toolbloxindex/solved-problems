# Verification and replay

Version 3 review draft, 6 December 2026. The predecessor is [version 2](https://doi.org/10.5281/zenodo.24902100). The article covers the three published theorems, the exact thresholds at lengths 15, 17, 19 and 21, and the explicit cycle-exchange bound for odd lengths at least 1000. Section 5 gives the theorem crosswalk.

## Cycle-exchange bound

Article Theorem 8 and §10 give the complete written proof. The main Python check enumerates labeled cores containing a fixed spanning cycle of order 3–6 and checks rational margins. The independent program samples 300 seeded Hamiltonian cores of order 7–9, computes spanning-path endpoints by subsets, and minimizes the number of low–low cycle edges by depth-first search. It checks 3,409 eligible attachment sets. Both checks are supplementary to the written proof.

```sh
sha256sum -c SHA256SUMS
mkdir -p .work
nice -n 10 python3 -I -B code/verify_stage8.py > .work/exchange.txt
cmp .work/exchange.txt data/stage8/verification.txt
nice -n 10 python3 -I -B review/check8.py > .work/exchange-independent.txt
cmp .work/exchange-independent.txt data/stage8/review.txt
```

## Length 21

Article Theorem 7 and §9 give the written reductions and specify the finite computation. The profile stream contains 94 necessary degree pairs. A line gives the minimum core edge count identifying the boundary, high clique order, total missing cross edges, 20 sorted row and column deficits, the core edge cap, and a 0/1 indicator for the independent-set cover test. The next program realizes the retained profiles and emits 88 core representatives. Each output line gives the core edge floor and edge count, disposition, a witness subset mask for a red exclusion (0 otherwise), and 20 adjacency masks. Bits are numbered 0 through 19. The certificate check independently recomputes Hamilton-path endpoints by joining complementary ten-vertex paths and verifies every recorded disposition. It checks the graph stream without independently generating the stream.

```sh
sha256sum -c SHA256SUMS
mkdir -p .work
for task in profiles cores certificate; do
  nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -pedantic \
    "code/verify_stage7_$task.cpp" -o ".work/check-$task"
done
nice -n 10 .work/check-profiles > .work/profiles21.txt
cmp .work/profiles21.txt data/stage7/profiles.txt
nice -n 10 .work/check-cores < .work/profiles21.txt \
  > .work/cores21.txt 2> .work/summary21.txt
cmp .work/cores21.txt data/stage7/cores.txt
cmp .work/summary21.txt data/stage7/summary.txt
nice -n 10 .work/check-certificate < .work/cores21.txt > .work/certificate21.txt
cmp .work/certificate21.txt data/stage7/certificate.txt
```

The three runs took 0.92, 28.94 and 4.13 seconds, with peak resident memory of 9,560, 8,184 and 90,396 KiB respectively, on Linux with an Intel Core i5-10400 and g++ 15.2.0. The output confirms 23 non-Hamiltonian cores, 21 exclusions by blue attachment counts, and 44 exclusions by red density.

A separate boundary check recomputes the block and exterior edge counts and verifies the equality-case endpoint types by a multiplicity dynamic program.

```sh
nice -n 10 python3 -I -B review/check21_boundaries.py > .work/boundaries21.txt
cmp .work/boundaries21.txt data/stage7/review-boundaries.txt
```

## Length 19

Article Theorem 6 and Section 8 give the proof. The first command checks the strict block margins and the nine possible cross-deficit profiles. The second program checks the spanning-path assertions for the five red-density templates, consisting of 782 ordered endpoint pairs and a negative control. The graph-theoretic proof constructs those paths separately.

```sh
sha256sum -c SHA256SUMS
mkdir -p .work
nice -n 10 python3 -I -B code/verify_stage6_profiles.py > .work/profiles.txt
cmp .work/profiles.txt data/stage6/profiles.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -pedantic \
  code/verify_stage6_endpoints.cpp -o .work/check19
nice -n 10 .work/check19 > .work/endpoints.txt
cmp .work/endpoints.txt data/stage6/endpoints.txt
```

The two checks took 2.43 and 0.09 seconds elapsed with Python 3.14.4 and g++ 15.2.0 on Linux, Intel Core i5-10400. The accompanying resource files record peak memory. The deficit list check is part of the proof. The endpoint computation is supplementary.

The separate length-19 review recomputed the deficit profiles with a different enumerator. Run it from the same directory and compare its output with `data/stage6/review-profiles.txt`.

```sh
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -pedantic \
  review/check19_profiles.cpp -o .work/review-profiles19
nice -n 10 .work/review-profiles19 > .work/review-profiles19.txt
cmp .work/review-profiles19.txt data/stage6/review-profiles.txt
```

## Length 17

From the extracted review bundle, verify the inputs, compile the C++ checker and regenerate the exact adjacency stream.

```sh
sha256sum -c SHA256SUMS
mkdir -p .work
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -pedantic \
  code/verify_stage5_paths.cpp -o .work/verify_paths
nice -n 10 python3 -I -B code/verify_stage5_cores.py > .work/cores.txt
sha256sum .work/cores.txt
nice -n 10 .work/verify_paths < .work/cores.txt > .work/verification.txt
cmp .work/verification.txt data/stage5/verification.txt
```

The generated adjacency stream has SHA-256 `68bf806ac501f34d8a4e97834a26934365e7793fc2ec705cdc66d06c5551f860`. The output gives 6,665 represented cores, including 6,662 with a spanning cycle. At block order 20, the edge bound excludes 6,658, and the red density test excludes the remaining four. At block order 21, the edge bound excludes 6,437, and the red density test excludes the remaining 225. The program also checks endpoint controls in a complete graph and a chordless cycle. The resource log records elapsed CPU and wall time and peak resident memory for a replay of the finite calculation, excluding compilation. The tools were Python 3.14.4 and g++ 15.2.0 on Linux, Intel Core i5-10400.

The independent check uses complementary eight-vertex paths for the endpoints. From the same directory and with the regenerated stream:

```sh
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -pedantic \
  review/check17.cpp -o .work/check17
nice -n 10 .work/check17 < .work/cores.txt > .work/independent17.txt
cmp .work/independent17.txt data/stage5/independent.txt
```

## Length 15

Article Theorem 4 and Section 6 give the written proof and its supporting lemmas. Replay the two author checks and the separate endpoint check.

```sh
nice -n 10 python3 -I -B code/verify_stage4.py
nice -n 10 python3 -I -B code/verify_stage4_closed_core.py
nice -n 10 python3 -I -B review/check15.py
```

Compare outputs with `data/stage4-verification.txt`, `data/stage4-closed-core.txt` and `data/review15-verification.txt`, respectively.

## Public version 2

The public source archive is included unchanged under `previous/`. Its SHA-256 is `129406fe2f168775fe00bccdc5ccc62abba08c60cf96f4de83263305e1396ea9`. Extract it into a fresh directory and run the original checks from there.

```sh
mkdir -p .work/version2
tar -xzf previous/tree-odd-cycle-ramsey-threshold-sources.tar.gz -C .work/version2
cd .work/version2
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B code/redteam_2.py
nice -n 10 python3 -I -B code/redteam_1.py
```

Article Theorem 1 is proved in Section 4, with arithmetic checks in `verify_stage2.py` and `redteam_2.py`. Theorem 2 is proved in Section 3, with criterion instances and model embeddings checked by the same programs. Theorem 3 and the first-edition proof at length 11 are in Section 4. Replay `redteam_1.py` for the first-edition checks. The four finite SAT traces and their commands are included in the public archive under `data/certificates/` and `code/README.md`.

## Public version 1

Article Theorem 3 and §4 reproduce the first edition's threshold theorem and Hamilton-connected subgraph criterion. The archived original source has SHA-256 `db142c99772240a6c1cfdfa9d4acebaa9f74c56bade3f83365a90e58cd6be6ae`. The original checks and supplementary certificate commands are also in the public version-2 archive. To use the version-1 copy, set `DRAT` to an executable [DRAT-trim](https://github.com/marijnheule/drat-trim) path before running these commands.

```sh
mkdir -p .work/version1
tar -xzf previous/public-v1.tar.gz -C .work/version1
cd .work/version1
mkdir -p .work
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -I -B code/redteam_1.py
nice -n 10 python3 -I -B code/check.py data/certificates/*.cnf
for cnf in data/certificates/*.cnf; do
  nice -n 10 gzip -dc "${cnf%.cnf}.drat.gz" > .work/replay.drat
  nice -n 10 "$DRAT" "$cnf" .work/replay.drat > .work/drat.log
  tr '\r' '\n' < .work/drat.log | awk '/^s VERIFIED$/ { print; verified=1 } END { exit !verified }'
done
```

## Article build and assurance

Use `nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error article.tex` from the extracted review bundle. The bibliography and sources are supplied. Codex (GPT-6, session model variant unspecified) derived and checked the written deductions, wrote and ran the finite checks, checked the literature, and prepared the exposition. Separate earlier Codex sessions independently reviewed the mathematical results. The length-21 generator has an independent coverage audit and the complementary-path algorithm checks every disposition in its output. The consolidated edition awaits independent review of its coverage and presentation. The Ramsey statements await Lean and human expert verification.

Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).
