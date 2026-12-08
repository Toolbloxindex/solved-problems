# Example verification

Extract the replay archive and run `sh replay.sh` in the extracted directory. The script verifies `SHA256SUMS` and compares its two runs with the bundled plain-text outputs. The original run used Python 3.14.4 and exact arithmetic. The first script checks the word coefficients and modular arithmetic. The independent script computes group products and inverses in explicit word quotients and checks the sample Hughes subgroups and class-five example. The two universal theorems use the written proofs in the paper. Human expert and Lean kernel verification are pending.
