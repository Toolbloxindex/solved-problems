# Arithmetic replay

Extract the replay archive and run `sh replay.sh` with Python 3.14.4.
The first program reproduces the 26 CSV rows for norms d and d+1 over the
range 2 ≤ d ≤ 14 and checks the degree estimate through weight 15. The
independent program enumerates supports in fixed target cycles, verifies
28 cases by direct permutation enumeration, and computes the exact
rational ranks and degree controls summarized in its output file. The
written proofs in the paper establish the general claims.

The paper verification appendix describes the rank certificates and gives
the replay archive digest. Text CC BY 4.0. Code Apache-2.0.
