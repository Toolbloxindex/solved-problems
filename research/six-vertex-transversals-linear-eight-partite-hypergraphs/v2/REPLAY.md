# Replay the computer-assisted proof

From the root of the extracted supporting archive, run `bash replay.sh` with Bash, GCC 15.2.0 in C++20 mode, CPython 3.14.4, and the usual Unix text and checksum utilities. The original runs used an Intel Core i5-10400 and ran search processes at niceness 10.

The script checks file hashes, reproduces the carried-forward arithmetic and published controls, and checks the anchor shapes, marked-root signatures and incident sizes. The solver rosters under `stage-4/` list the number of specified blocks followed by the block masks, with marked-side labels where used. Each completed solver record gives a candidate count, the search node count and whether a feasible family was found. The four- and three-anchor inputs are split into three round-robin shards and reassembled in their original order for comparison. Each expected record is an exclusion. The total is 2,365 distinct search inputs, including four inputs checked by both six-anchor traversals.

The independent root enumerator uses allocations to point cells and compares full signatures. The independent computation audit also reran both C++ traversals. Reproduction here is a source replay. A proof trace and Lean formalization remain pending.
