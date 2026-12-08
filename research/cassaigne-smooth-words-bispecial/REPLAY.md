# Replay the finite verification checks

Extract the replay archive, enter its root and run `sh replay.sh` with
Python 3.14.4. The manifest checks each input before either script runs.
The first script expands both children literally and enumerates binary
words by their finite derivative. The independent script builds the full
finite language by right extension and detects the strong bispecials from
their two-sided extensions. Each script computes its exponent comparisons
with exact rational intervals. Neither script uses third-party packages.

The first script checks the moment identity through height 8 and the counting
identity through length 12. The second checks the moment identity through
height 5, the second difference through length 62 and the count through
length 64, including p(64) = 4302. These are spot checks of the written
proofs. The source frequency bound is used as published.

Both checks were rerun under niceness 10 on an Intel Core i5-10400.
Each completed in under two elapsed seconds.
