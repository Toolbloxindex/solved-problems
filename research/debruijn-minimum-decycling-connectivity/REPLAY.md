# Replay the certificates

The full binary de Bruijn digraph of order eight has 194,133 F-components of minimum vertex decycling sets, connected by I-moves. The checked tree supplies paths of at most 15 I-moves to the component of the specified Mykkeltveit set. The mathematical reduction is in the paper. The replay uses exact computation, with independent machine review. Human expert review and Lean kernel verification are pending.

Verify the archive manifest and build the pinned DRAT-trim checker from its original source. Its license and copyright notice remain with that distribution. The replay uses Bash, coreutils, gzip, ripgrep, a C compiler, a C++20 compiler and Python 3.

```sh
sha256sum -c SHA256SUMS
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
curl -fSsL https://raw.githubusercontent.com/marijnheule/drat-trim/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c -o .scratch/drat-trim.c
printf '%s\n' 'd834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee  .scratch/drat-trim.c' | sha256sum -c
nice -n 10 cc -O2 .scratch/drat-trim.c -o .scratch/drat-trim
bash replay.sh .scratch/drat-trim
```

The script rebuilds the exact tree and the 256-variable, 205,439-clause DIMACS formula. It checks all 194,132 quotient tree edges, checks 388,264 concrete I-moves with a separate implementation and checks both the DRAT proof and its positive-hint LRAT export. Expect `s VERIFIED` and a final confirmation of the empty clause. The order-eight DIMACS SHA-256 is `9251ad26eee235d92482070a7638775ac2e5d156d3531feec4c0266270d7f516`.

The archive also includes the SAT generator. To reproduce the search, obtain [PicoSAT 965](https://fmv.jku.at/picosat/) from its original distribution, SHA-256 `15169b4f28ba8f628f353f6f75a100845cdef4a2244f101a02b6e5a26e46a754`. Build it with `./configure.sh --trace` and `make -j2 picosat libpicosat.a`. Compile `code/census.cpp` against the PicoSAT header and static library. With output paths `OUTPUT` and `CYCLES`, use `8 500 888 OUTPUT CYCLES 14 -` for sample generation and `8 1 773 OUTPUT CYCLES 17 TREE` for the exclusion search, with `TREE` the decompressed certificate tree. The solver's `-r` proof output has a single RUP header line removed when preparing DRAT-trim input.
