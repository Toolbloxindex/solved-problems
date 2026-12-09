# Verification replay

Run `sh replay.sh` from the extracted replay archive using Python 3.14.4. The script checks the stored hashes, reruns the two stage proof checks and the independent review checks, then compares their deterministic outputs byte for byte. The benchmark file records a separate timing run. The computations check finite instances of the written reductions. Human expert review and Lean formalization are pending.
