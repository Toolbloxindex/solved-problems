# Replaying the cycle positivity certificate

Run from the campaign directory. The first check needs only a C++20 compiler, gzip, and the certificate. All computations used `nice -n 10`. The original machine used an Intel Core i5-10400 and GNU g++ 15.2.0. The two replays test all rows, not a sample.

```bash
set -euo pipefail
mkdir -p .scratch/stage3
sha256sum data/stage3-certificate.hex.gz
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic code/stage3_replay.cpp -o .scratch/stage3/replay
nice -n 10 gzip -dc data/stage3-certificate.hex.gz | nice -n 10 .scratch/stage3/replay
```

Expected: SHA-256 `87d8d3c5047c5164e2c1025aaa47b9189af45aba46f4cd5cfa1bf278218b692a`; 5,697 good orbits zero; 29,825 bad orbits strictly positive; minimum floor sum 309,004,697,674. The C++ check has no BLAS, solver, external incidence file or rank input. It took 46.51 seconds on one core, 25 MiB RSS. See the [verification receipt](../data/stage3-verification.txt) and [theorem](../POSITIVITY-BARRIER.md#3-the-exact-base-case-at-length-12).

Second integer implementation and length-11 threshold control (assembly outputs are temporary and use about 1 GiB disk):

```bash
nice -n 10 g++ -O3 -std=c++20 code/stage3_matrix.cpp -o .scratch/stage3/matrix
nice -n 10 .scratch/stage3/matrix .scratch/stage3/n12
nice -n 10 python3 -I code/stage3_check_csr.py .scratch/stage3/n12 data/stage3-certificate.hex.gz
nice -n 10 g++ -O3 -std=c++20 code/parity_rank.cpp -o .scratch/stage3/rank
nice -n 10 .scratch/stage3/rank 11
```

Expected: Python reports `[5697, 7455, 22370]`, the same minimum floor sum, and shift 13,718. The two bad counts distinguish whether any one-edge contraction admits the state. At $C_{11}$ the rank control is `cycle_rank_mod2=1699`. Its rational upper bound is the exact character trace in the proof.

Optional **discovery**, not needed to verify a certificate: once the assembly has run, use a Python 3.14 environment with NumPy 2.5.5, SciPy 1.18.1 and python-flint 0.9.0/FLINT 3.6.0. Quantities chosen by numerical QR or the margin search can vary with the BLAS or libraries. Replay the result to establish its signs; merely finding a solution to the square system does not guarantee all good rows vanish. Run one command at a time:

```bash
export OPENBLAS_NUM_THREADS=4 OMP_NUM_THREADS=1
p=.scratch/stage3/n12
nice -n 10 python3 code/stage3_quotient.py "$p"
nice -n 10 python3 code/stage3_margin.py "$p"
nice -n 10 python3 code/stage3_precert.py "$p"
nice -n 10 python3 code/stage3_exact.py "$p" .scratch/stage3/reconstructed.hex.gz
nice -n 10 python3 -I code/stage3_check_csr.py "$p" .scratch/stage3/reconstructed.hex.gz
```

The integer replay scripts are the verification record. `stage3_lp.py` also contains an unused-by-the-proof direct LP interface to HiGHS; the tested wheel lacked the optional HiPO backend. The witness was found by the quotient/margin search instead.
