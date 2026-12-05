# Replaying the twelve-vertex certificate

The upper bound is a written proof in the paper, not an exhaustive
computer search. This archive verifies the lower witness.

1. Unpack the archive in an empty directory and change into it.
2. Run `sha256sum -c SHA256SUMS`.
3. Run `nice -n 10 python3 -B code/check_supports.py` for the short certificate.
   The expected output is `56 distinct exposed edges (28 antipodal orbits); all 12 points extreme and rank 4`.
4. To independently recount the same edge set, run
   `nice -n 10 python3 -B code/verify.py --input data/witness12.json --both --write /tmp/cs12-edges.json`.
   Compare `/tmp/cs12-edges.json` with `data/witness12-verified.json`.
5. The independent review algorithm is `nice -n 10 python3 -B code/redteam1_exact.py`.
   It uses strict integer Fourier–Motzkin elimination; controls on perturbed
   point sets and small graphs are separate from the certificate. Expect
   the labelled witness edge set and checks in `data/redteam1-exact.txt`,
   with timing depending on platform.

The point array in `data/witness12.json` places the six displayed
representatives first and then their negatives in matching order.
Indices in `data/witness12-supports.json` and `data/witness12-verified.json`
are zero-based. Each `endpoints` pair names two of these points; `c` is
an exact rational functional (integer or numerator/denominator strings).
Both endpoints have value 1 and the other ten points have value less
than 1. Negating the functional gives the supporting functional for
the opposite edge. Incidence with the certified edges and the rank of
the first four representatives give the vertex count and dimension.

No Python dependencies beyond the standard library. The reported
replays used Python 3.14.4. Do not invoke Python with `-O`: assertions
check the proof certificates. The certificate and documentation are
CC BY 4.0; the scripts are Apache-2.0.
