# Finite verification

Extract the replay archive and run sh replay.sh with Python 3.14. It verifies the SHA-256 manifest, reproduces the binary rank-three control, checks the root witnesses and Steinberg zeros, and evaluates the polynomials directly at 3. Run sh replay.sh --regenerate to recompute the full exact polynomial tables with the packed-field algorithm and compare all non-timing fields. The original regeneration took about 195 seconds on an Intel Core i5-10400.

The certificate is JSON Lines. The labels array orders the rows and columns as partitions. In polynomial, the coefficients are in increasing degree and an empty array denotes zero. The separate root-witness check uses the block trace formula and shares symmetric-group character routines with the main code. The written proof applies at every rank and prime power. These finite checks support it.
