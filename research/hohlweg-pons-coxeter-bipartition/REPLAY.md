# Replay the exact computations

Unpack the replay archive and run 'bash replay.sh' from its root with Python 3.14.4. The script verifies the SHA-256 manifest, reruns the two affine rank-three computations and both H4 computations, compares their outputs with the supplied tables, and checks the aggregate and control data. The versioned paper cites the archive and its SHA-256.

The affine JSON Lines tables record the number of types, realizable nonidentity sign patterns, compatible ordered pairs and violations. Both programs compare 12, 26 and 58 pairs, respectively, and find zero violations. The H4 CSV files count elements, bipartitionable elements, unordered proper bipartitions and violations at each of the 61 lengths. The primary CSV also gives weak-order interval visits. The totals are 14,400 elements, 2,039 bipartitionable elements and 10,967 pairs with zero violations.

These replays use exact integer or rational arithmetic. The paper states the mathematical reductions that justify the finite checks. The extra CSV files are finite-ball and published-example controls.
