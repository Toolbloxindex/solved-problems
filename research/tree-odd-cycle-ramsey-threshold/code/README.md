# Replay the stage

Run from the campaign root. Initial runs used GCC 15.2.0, Python 3.14.4, CaDiCaL 3.0.1, nauty 2.9.3 and a DRAT-trim build. Third-party source is used as a build dependency. The stage includes its own source, logs, DIMACS files and compressed DRAT proofs.

- CaDiCaL, MIT. [Release 3.0.1](https://github.com/arminbiere/cadical/tree/rel-3.0.1).
- nauty, Apache-2.0. [Source releases and manual](https://users.cecs.anu.edu.au/~bdm/nauty/).
- DRAT-trim, MIT. [Source](https://github.com/marijnheule/drat-trim). The exact executable hash from the run is recorded in the tool manifest.

## Setup

Set the two source paths below to already built upstream source directories. The nauty directory needs the objects used to link its default geng binary. Set DRAT to the path to the DRAT-trim checker.

~~~sh
mkdir -p .work
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic \
  -I "$CADICAL_SRC/src" code/cegis.cpp "$CADICAL_SRC/build/libcadical.a" -o .work/cegis
nice -n 10 g++ -O3 -std=c++20 -Wall -Wextra -Wpedantic \
  code/extensions.cpp -o .work/extensions
for variant in geng-ramsey geng-fast; do
  extra=()
  if [ "$variant" = geng-ramsey ]; then extra=(-DRAMSEY_NO_QUICK); fi
  nice -n 10 gcc -O3 -DWORDSIZE=32 -DMAXN=WORDSIZE -DPRUNE=ramsey_prune \
    "${extra[@]}" -I "$NAUTY_SRC" "$NAUTY_SRC/geng.c" code/prune.c \
    "$NAUTY_SRC"/{gtoolsW,nautyW1,nautilW1,naugraphW1,schreierW,naurng}.o -o ".work/$variant"
done
nice -n 10 python3 -I code/trees.py 10 --geng "$NAUTY_SRC/geng" --output .work/trees.json
cmp .work/trees.json data/trees.json
~~~

## Controls and proof artifacts

~~~sh
sha256sum -c data/SHA256SUMS
nice -n 10 python3 -I code/check.py data/certificates/*.cnf
for cnf in data/certificates/*.cnf; do
  nice -n 10 gzip -dc "${cnf%.cnf}.drat.gz" > .work/replay.drat
  nice -n 10 "$DRAT" "$cnf" .work/replay.drat
done
nice -n 10 python3 -I code/run_sat.py 5 3
nice -n 10 python3 -I code/run_sat.py 7 5
nice -n 10 python3 -I code/run_sat.py 9 6 --seconds 12
~~~

Each clause contains one sign only. A negative clause excludes a red copy of the specific tree and a positive clause excludes a blue cycle. The Python check reconstructs pairs from DIMACS and verifies the shape of every clause. DRAT checks unsatisfiability of the resulting subset of valid clauses. The $m=9$ SAT runs report deadlines. Their CNFs have no proof and are unnecessary to replay the finite result.

## Exhaustive checks

~~~sh
nice -n 10 python3 -I code/run_exhaustive.py 5 3
nice -n 10 python3 -I code/run_exhaustive.py 7 5
nice -n 10 python3 -I code/run_exhaustive.py 7 6
nice -n 10 python3 -I code/run_exhaustive.py 9 6
nice -n 10 python3 -I code/run_exhaustive.py 11 7
nice -n 10 python3 -I code/run_exhaustive.py 11 8 --only 0 1 2 3 --seconds 65
nice -n 10 python3 -I code/run_exhaustive.py 11 8 --only 4 5 6 7 --seconds 65 --geng .work/geng-fast
nice -n 10 python3 -I code/run_exhaustive.py 13 9 --only 13 --seconds 60 --geng .work/geng-fast
for tree in .work/exhaustive/m9-n6-N11-*.tree; do
  nice -n 10 .work/extensions 11 9 6 "$tree"
done
for tree in .work/exhaustive/m11-n7-N13-*.tree; do
  nice -n 10 timeout 45 .work/extensions 13 11 7 "$tree"
done
~~~

Pass host 8, samples 500 and arguments 7 5 to reproduce the first extremal sample log. Pass host 10, samples 500 and arguments 9 6 for the second. In these runs all surviving graphs were retained. Timeout and CPU times depend on contention.

The nauty hook uses canonical augmentation. Both forbidden-subgraph conditions are hereditary under induced vertex deletion, so the hook can discard an entire branch on finding either pattern. Any new blue cycle must use the newest vertex. The original implementation checks this by subset and endpoint dynamic programming, and the fast variant adds a bounded DFS before the same dynamic program. The tree check maps vertices in decreasing pattern degree order and checks all edges to previously assigned vertices.

The separate extensions program uses every labeled one-vertex extension of each surviving parent and removes exact duplicates by an independent isomorphism search. Its tree search uses parent-first order and its blue cycle check uses DFS. Induction on the host order proves coverage because deleting a vertex of any survivor gives a preceding survivor. Equal degree signatures only restrict the set of possible isomorphisms. Adjacency and nonadjacency are both checked in deduplication. No graph generator or SAT solver is linked into this second exhaustive program.
