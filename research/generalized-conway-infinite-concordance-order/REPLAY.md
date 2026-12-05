# Verify the uniform Conway seed certificates

Extract the certificate archive and change to its root. CPython 3.14.4 and the standard library were used for the published runs. The portable wrapper gives every checker a one-hour deadline, and the shell driver runs checker processes sequentially at `nice -n 10`.

```sh
sha256sum --check SHA256SUMS
bash replay.sh core
bash replay.sh reconstruction
```

The core replay checks 208 polynomial regions and 1,388 target columns, 48 graph controls, the 36 finite rational ranks and witnesses, and 34 independent specialization controls. The additional graph reconstruction derives each polynomial matrix from actual signed differential and action columns and compares its digest against the frozen symbolic matrices. The JSON Lines receipts include region and grade, column counts, SHA-256 digests of the canonical sparse polynomial matrices and pivot sequences, and counts of nonconstant pivots and unresolved targets. The finite receipts record exact ranks, dimensions and source witnesses. The code regenerates the matrices and checks the identities. The receipts are comparison data.

Both checkers use the same diagram wiring and dotted Frobenius conventions. The polynomial degree bound, validity of the unit projections and topological identification use the written proof. Both independent reviews are included. Machine-reviewed only. Human expert verification and Lean formalization remain pending.

Mathematical text and PDF are licensed CC BY 4.0. Project computational code is licensed Apache-2.0. Code with graph and tangle routines from earlier campaign checks preserves the credited upstream file names. See `LICENSE-TEXT.md` and `LICENSE-APACHE-2.0.txt`.
