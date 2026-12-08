# Replay the finite simple type proof

Extract the replay archive and run from its root. The programs use exact integer arithmetic. The archived runs used CPython 3.14.4 and GCC 15.2.0 on an Intel Core i5-10400. The central C++ run used six OpenMP threads and approximately 5.32 GiB of peak resident memory. Budget at least 6 GiB free before starting it.

## Verify the archived inputs and logs

```sh
sha256sum -c SHA256SUMS
for type in B2 F4 E6 E7; do nice -n 10 python3 -B code/verify.py "$type"; done
nice -n 10 python3 -B code/verify.py E8 --orbit
nice -n 10 python3 -B redteam-1/independent.py
```

The rank-two control reproduces Kanakubo’s Examples 3.3 and 4.4. The single-index E₈ check independently recomputes the principal height distributions and validates the archived height records, signed reflection of the root factors, monomial witnesses and lowest monomials. The separate implementation checks the order transport, commuting and parent rules and selected E₈ layers. See the article’s verification appendix for the exact coverage.

## Regenerate the C++ orbit logs

```sh
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
nice -n 10 g++ -std=c++20 -O3 code/finite-orbit.cpp -o .scratch/finite-orbit
for root in 1 2 3 5 6 7 8; do
  nice -n 10 .scratch/finite-orbit "$root" > ".scratch/e8-orbit$root.jsonl"
  nice -n 10 python3 -B code/verify.py E8 --orbit --root "$root" --log ".scratch/e8-orbit$root.jsonl"
done
nice -n 10 python3 -B code/dimensions.py E8 > .scratch/dimensions.jsonl
nice -n 10 python3 -B -c 'import json; d=[json.loads(line) for line in open(".scratch/dimensions.jsonl")]; print(*d[3]["counts"])' > .scratch/height4.txt
nice -n 10 g++ -std=c++20 -O3 -march=native -fopenmp code/finite-orbit-levi.cpp -o .scratch/finite-orbit-levi
OMP_NUM_THREADS=6 nice -n 10 .scratch/finite-orbit-levi 4 < .scratch/height4.txt > .scratch/e8-orbit4-levi.jsonl
nice -n 10 python3 -B code/verify.py E8 --orbit --root 4 --log .scratch/e8-orbit4-levi.jsonl
```

Compare the exact counts in the regenerated JSON Lines files with the records under `data/`. Unordered sets and thread scheduling can select different valid witnesses on a different platform. The replay validates witnesses directly. The central run checks 3,499,005,406 forms through height 135, with 44,591,858 direct negative checks and 45,029,560 direct positive checks. The complete independent replay of the central run and the direct traversals matched their archived logs byte for byte.

## Packed representation control

```sh
nice -n 10 g++ -std=c++20 -O1 -g -fsanitize=undefined redteam-1/packing-control.cpp -o .scratch/packing-control
nice -n 10 .scratch/packing-control
```

The control verifies 20,000 coefficient round trips and exact lookup in a set of 512 full-hash collisions. Text is CC BY 4.0 and code is Apache-2.0.
