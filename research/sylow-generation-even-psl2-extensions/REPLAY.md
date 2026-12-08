# Finite verification

Run `sh replay.sh` in the extracted archive with Python 3.14.4. The checker constructs the two finite groups directly using matrices and permutations. It enumerates conjugacy classes, computes the commutator images of the group and the first commutator image, and checks generation in the six Sylow subgroups selected by the script. It also checks 384 odd-prime inversions and the nonsplitting witness. `redteam-2/check.txt` is the exact expected stdout certificate. `SHA256SUMS` pins the checker, expected output and replay instructions. The family theorems use the written proofs.

The checker was written in an independent OpenAI Codex (GPT-6 family) review session on 8 December 2026. License: code [Apache-2.0](LICENSE-APACHE-2.0.txt), text [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
