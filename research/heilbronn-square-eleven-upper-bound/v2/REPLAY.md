# Replay the eleven-point square bound of 1/24

The companion archive contains the exact integer checker, the portable
rational split-tree projection, per-leaf outputs and independent
validation tools. Run the following in the extracted directory with
GCC 15.2.0 and Python 3.14.4. The proof uses all leaves of the partition
reconstructed from the split locations of Panorias, corrected v1.1,
§§3 and 7–8. The archive's tests compare the new eleven-point
computations with the saved closure data. [Panorias v1.1](https://doi.org/10.5281/zenodo.24186293)

    mkdir -p .work
    sha256sum -c SHA256SUMS
    nice -n 10 g++ -pipe -std=c++20 -O3 -Wall -Wextra -DAUDIT_CORNERS -Icode code/stage3/cover11.cpp -o .work/cover11
    replay() {
        nice -n 10 python3 -I -B -c 'import runpy,sys; sys.path.insert(0,"code"); runpy.run_path("code/replay_stage3.py",run_name="__main__")' "$@"
    }
    replay .work/cover11 data/stage3/support-splits.tsv.gz .work/full 1/24 --depth 4 --assignments 800 --workers 4

The initial replay closes 240 F4, 838 F5 and 2,605 F6 leaves. Its exit
status is 1. Only F6 boxes rootLRLRRRLRLRLRRRR and rootRRLRLRLRLL
are unresolved. Continue with the retry and row reconciliation.

    replay .work/cover11 data/stage3/support-splits.tsv.gz .work/retry 1/24 --families 6 --depth 10 --assignments 3200 --local 600 --workers 2 --residual .work/full
    nice -n 10 python3 -I -B code/redteam3-check.py --replay .work/full .work/retry

The retry must exit zero with both F6 boxes closed. The row check
compares statuses and counters for all inputs and the two retries.
Use fresh directories for each replay. To run the separate rational
partition, strip and witness checks, put the three original corrected
Panorias archives named Heilbronn10_Certificates_M{4,5,6}_v1.1.zip in
.work, then run the native probe and Python oracle. The portable full
replay above requires only the files in the companion archive.

    nice -n 10 g++ -pipe -std=c++20 -O2 -Wall -Wextra -Wno-return-type -DAUDIT_CORNERS -fsanitize=undefined -fno-sanitize-recover=all -Icode code/redteam3-probe.cpp -o .work/probe
    nice -n 10 python3 -I -B code/redteam3-check.py --probe .work/probe
    nice -n 10 python3 -I -B code/check_goldberg.py > .work/goldberg.csv
    cmp data/goldberg11-determinants.csv .work/goldberg.csv

The exact check reads Goldberg's coordinates as reconstructed by
Sudermann-Merx, Appendix B, Table 14. [Goldberg (1972)](https://doi.org/10.1080/0025570X.1972.11976214) · [Exact coordinates](https://arxiv.org/html/2603.11107v3#A2.T14)

The theorem, AI-use statement, limitations and source citations are in
the article. The exact eleven-point optimum remains open. Human
expert and Lean verification are outstanding. Article text and PDF are
CC BY 4.0, and source code is Apache-2.0. Panorias's externally
distributed archives retain their own licences.
