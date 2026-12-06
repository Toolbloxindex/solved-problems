# Replay and verification

The theorem is a written deduction with independent machine review. The case checks below supplement the proof. Two exhaustive runs for cycle length 11 hit their time limits. The all-tree claim at that length follows from the written proof.

From the source archive, run:

~~~sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -I -B code/redteam_1.py
~~~

The independent checker reconstructs 3,454 clauses of four finite SAT instances, checks free-tree generation and the bound's arithmetic through odd cycle length 20,001, and tests the reduced length-11 ear-forest embedding. Expected output is in [the replay log](data/independent-replay.log). For DRAT certificates and both exhaustive algorithms, see the [build and replay commands](code/README.md) and [tool versions and hashes](data/tools.txt). The proof and code have no human expert sign-off.

Text and PDF are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is [Apache-2.0](LICENSE-APACHE-2.0.txt).
