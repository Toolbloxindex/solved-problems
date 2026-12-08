# Replay the finite checks

Use CPython 3.14.4. Run `sha256sum -c data/SHA256SUMS` and then `sh replay.sh` in the extracted directory. The replay compares all output fields apart from CPU time. The six main runs enumerate every kernel for each tested configuration. The binary configurations are exhaustive after affine basis normalization. The ternary configurations are sampled or targeted. The independent script uses intersections of dual hyperplanes, pair-difference coset comparisons and arithmetic over prime fields and the field with four elements. It also checks projection minima and four instances of the grid converse. The paper contains the proofs over arbitrary fields.

OpenAI Codex wrote the main and independent replay programs in separate sessions. Human expert review and Lean verification are pending.
