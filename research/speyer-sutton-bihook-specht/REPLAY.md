# Verification replay

Run `bash replay.sh` from the extracted archive root with Python 3.14.4. The archive uses a SHA-256 manifest, JSON Lines integral constraint matrices and plain-text replay transcripts. The forward checker enumerates tableau weights, verifies the base tables, and compares 84 selected leading coefficients against integral KLR action matrices at quantum characteristics three through eight. The separate checker removes cells in reverse entry order, computes Kleshchev, Mathas and Ram's degrees directly, and checks independent leading-coordinate elimination and residue deletion through quantum characteristic 24. The preprint gives the argument for the unrestricted range.

The checks were run on x86-64. The written proof received independent AI mathematical review and exact arithmetic checks. Human expert and Lean kernel verification are pending.

Text and PDF are licensed under CC BY 4.0. Code is licensed under Apache-2.0.
