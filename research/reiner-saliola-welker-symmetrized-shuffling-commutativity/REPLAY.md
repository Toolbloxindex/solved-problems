# Exact finite replay

Run `nice -n 10 sh replay.sh` after extracting the archive. The scripts use the Python 3.14.4 standard library. The marked-placement script constructs the symmetric and alternating pair matrices by binomial counts. It regenerates the JSON file of 128 symmetric and 108 signed witness entries in degrees 4 through 11. The script compares the regenerated file with the SHA-256 of the supplied file. Each entry gives the shape and the exact contrast; the signed contrast is scaled to an integer.

The independent script enumerates unlabeled set partitions and permutations directly in degrees 4 through 7. It checks all 88 admissible hook pairs, 26 witness entries, ten simple symmetric eigenlines and four alternating rank-one actions. It also checks 133 exact binary-shuffle expectations and 49 pair-sum signs with block sizes from 2 through 8. The program prints counts and elapsed time. The all-degree result follows from the written proof.
