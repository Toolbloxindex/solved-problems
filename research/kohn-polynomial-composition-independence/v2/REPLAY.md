# Replay the exact checks

Unpack the replay archive and run `bash replay.sh` from its root using Python 3.14.4. The script verifies `SHA256SUMS` and compares five exact-arithmetic outputs. The independent replay took 3.79 seconds on an Intel Core i5-10400 at 2.90 GHz.

The checks cover the affine witnesses and their Jacobians, quadratic translations, planar contact and degree cancellation, the cubic sextic obstruction, the fixed-cap degree estimates, and the explicit Morse coefficients. The paper gives the universal proofs and specifies the inputs and expected outputs for its certificates. The written proofs and exact arithmetic checks received independent AI review. Human expert review and Lean kernel verification are pending.
