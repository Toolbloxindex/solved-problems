# Replay the exact finite check

Run from the root of the source archive with a C++20 compiler. The publication replay used GCC 15.2.0. The certificate SHA-256 is `674addf147114f0877044cc441ef1b38499d6063808cd0e199e83e982d2edd11`.

```sh
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic -Werror code/stage5_verify_bridge.cpp -o .scratch/author
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic -Werror code/redteam5_check.cpp -o .scratch/independent
nice -n 10 .scratch/author data/stage5-bridge.cert
nice -n 10 .scratch/independent data/stage5-bridge.cert
nice -n 10 .scratch/independent --search
```

Each replay checks 3,006 labelled orders in 128 symmetry classes, 338 proof nodes and 122,897 rank exclusions. The optional search reconstructs an exclusion for each class without reading the certificate. The finite check uses exact arithmetic. The reduction from graph theory to the finite check received independent AI review. Human expert verification and Lean formalization remain outstanding. [Reviewed proof](BRIDGED-12-CYCLE-EXTERIOR.md) · [Independent review](REDTEAM-5.md) · [Publication replay](replay-fresh.txt)
