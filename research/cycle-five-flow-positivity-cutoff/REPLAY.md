# Replaying the 5-flow positivity-cutoff certificates

Run in the extracted companion archive. The text and PDF are licensed CC BY 4.0, and the checking code is licensed under Apache-2.0. OpenAI Responses API `gpt-6.2-sol high` produced the original proof and computations. OpenAI Codex (GPT-6 family) independently reviewed the argument and developed separate replay code. Publication replay is recorded in `RELEASE-REPLAY.txt`.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
mkdir -p .scratch/replay
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic -Werror \
  code/stage3_replay.cpp -o .scratch/replay/author
nice -n 10 gzip -dc data/stage3-certificate.hex.gz | nice -n 10 .scratch/replay/author
```

Expect 5,697 zero good orbits, 29,825 strictly positive bad orbits, and minimum floor-sum 309,004,697,674. The certificate SHA-256 is `87d8d3c5047c5164e2c1025aaa47b9189af45aba46f4cd5cfa1bf278218b692a`.

The independent replay rebuilds incidence from different orbit representatives and uses Python's exact arbitrary-precision integers. Allow about 118 MiB of temporary disk for the incidence stream. The last two commands check the length-11 rank and the trace, deletion, contraction and merge controls.

```bash
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic -Werror \
  code/redteam3_incidence.cpp -o .scratch/replay/incidence
nice -n 10 gzip -dc data/stage3-certificate.hex.gz | \
  nice -n 10 .scratch/replay/incidence .scratch/replay/c12.bin
nice -n 10 python3 -I -B code/redteam3_sign.py data/stage3-certificate.hex.gz .scratch/replay/c12.bin
nice -n 10 .scratch/replay/incidence
nice -n 10 python3 -I -B code/redteam3_boundaries.py
```

Expect the same signs on all 35,522 orbits, 61,638,150 incidences, and mod-2 rank 1,699 on the length-11 good orbits. The exact character average gives the rational invariant dimension 1,699. The written lift then proves the cutoff over all cycle lengths.

The archived reviewed texts preserve campaign-relative links. The earlier project Fourier identification is in Section 3 of the [5 December 2026 span article](https://doi.org/10.5281/zenodo.24862778). The original discovery and assembled-matrix checker can also be replayed using `code/STAGE-3-REPLAY.md`. The article contains the full argument and separates discovery from certificate verification.
