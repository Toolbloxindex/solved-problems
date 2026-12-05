# Replay

The structural theorem has a written proof. Its supporting arithmetic and finite fixtures can be checked with Python 3.14. The following commands run from the root of the extracted supporting archive.

```sh
sha256sum -c review-checksums.txt
nice -n 10 python3 -I code/curvature-check.py > curvature-replay.txt
diff -u data/stage2/curvature-check.txt curvature-replay.txt
nice -n 10 python3 -I code/redteam2-structural.py > structural-replay.txt
diff -u data/redteam2/structural.txt structural-replay.txt
nice -n 10 g++ -O2 -std=c++17 code/redteam2-lrup.cpp -o CHECKER
```

For the imported exclusion, get the seven CNF/LRAT pairs from [Song’s archive guide](https://doi.org/10.5281/zenodo.24785780). Check the ZIP digest in `data/redteam2/archive-sha256.txt`. Extract one pair at a time, compare the uncompressed SHA-256 values with `data/redteam2/SONG-APPENDIX-A.SHA256SUMS`, then run `nice -n 10 ./CHECKER BRANCH.cnf BRANCH.lrat`. Each proof must end at a checked empty clause. Compare the output with `data/redteam2/all-seven.txt`. Keep compressed certificates and checksums, and stream or remove intermediate data to keep scratch below 20 GB.

The independent encoding audit in `code/redteam2-encoding.py` checks the replayed symmetry definitions and the exhaustive split. See its command-line help, `data/redteam2/encoding.txt` and the pinned `REDTEAM-2.md` for the upstream encoder and Lean version, patch, base formula hash and axioms. The certificates come from Song’s external archive and are identified by their hashes here. The local C++ checker does not run inside Lean. The imported through-16 result was checked for applicability.
