# Replay the fifteen-part diameter-eight bound

Run from the root of the extracted sources and certificates archive. The replay uses Python 3 and a C compiler and requires no solver installation. The published runs used Python 3.14.4 and GCC 15.2.0 on an Intel Core i5-10400.

```sh
set -eu
nice -n 10 sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B stage-12/verify.py
nice -n 10 python3 -I -B redteam-12/independent.py
mkdir -p replay-work
nice -n 10 python3 -I -B stage-12/matching_cnf.py stage-12/certificates
nice -n 10 gcc -O2 redteam-1/drat-trim.c -o replay-work/drat-trim
for formula in stage-12/certificates/*.cnf; do
  name=${formula##*/}
  nice -n 10 replay-work/drat-trim "$formula" "stage-12/certificates/${name%.cnf}.rup" -U > "replay-work/${name%.cnf}.log"
  tr -d '\r' < "replay-work/${name%.cnf}.log" | grep -Fx 's VERIFIED'
done
nice -n 10 python3 -I -B stage-12/make_examples.py > replay-work/examples.json
cmp replay-work/examples.json stage-12/examples.json
```

The first verifier reconstructs the 2,048-word complement and checks seven explicit partitions. The independent program checks the same complement, local matching cases and eleven independently constructed partitions. The three DIMACS files encode the local matching obstructions. Their matching `.rup` traces use reverse unit propagation. Solver dependencies are required only for optional trace regeneration, described in [the stage replay guide](stage-12/README.md).

To color another diameter-at-most-eight input, use `nice -n 10 python3 -I -B stage-12/construct.py INPUT.json`, where the input is a JSON list of words encoded as integers from 0 to 4095. The output supplies sorted words, corresponding zero-based colors and cap placements. The article explains how the finite checks fit the written proof for arbitrary inputs.

The imported Raval data carry the original [MIT notice](LICENSE-RAVAL-MIT.txt). The bundled DRAT-trim source carries its own MIT notice.
