# Replay: cycle-extendible five-flow boundaries

Extract the certificate archive, then run from its root. The code uses the C++ and Python standard libraries only. Reviewed environment: Intel Core i5-10400, GCC 15.2.0, Python 3.14.4, one core per run.

```sh
sha256sum -c SHA256SUMS
sha256sum -c data/stage2-SHA256SUMS
mkdir -p .scratch
nice -n 10 python3 -I -B code/verify_stage2.py
nice -n 10 python3 -I -B code/redteam2_arithmetic.py
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror code/stage2_pair_rank.cpp -o .scratch/primary
nice -n 10 .scratch/primary > .scratch/primary.txt
sed -E '$s/ wall_s=.*//' .scratch/primary.txt > .scratch/actual.txt
sed -E '$s/ wall_s=.*//' data/stage2-pair-rank.txt > .scratch/expected.txt
diff -u .scratch/expected.txt .scratch/actual.txt
nice -n 10 g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror code/redteam2.cpp -o .scratch/independent
nice -n 10 .scratch/independent
```

The checks cover all 1,485 labelled two-pair templates (84 dihedral orbits), all six single-pair distances, and the small character/Burnside computations. The primary receipt lists the zero-based pairs, orbit size, bad-orbit count, lower bound on the union rank, and a witness of twelve incoming residues. The rank comparisons are rational: a nonzero binary minor gives a lower bound, and the 5,697 cycle rows give an upper bound. The two implementations do not use the same boundary normalization or elimination strategy. The archive also retains the pinned Stage 1 native source under `controls/` for its length-11 control; `code/parity_rank.cpp` is the Stage 2 revision. With the Stage 1 binary, `./parity_rank 11` reproduces the deterministic fields in `data/c11-parity.txt`.

Written proof with independent AI review and reproducible exact finite checks. No Lean formalization or human expert review. Code Apache-2.0; text and PDF CC BY 4.0.
