# Reproduce the sign certificate

From the extracted archive, run `sha256sum -c SHA256SUMS` and `sh replay.sh` with Python 3.14.4. The primary Python checker verifies the exact interval [0.690049, 0.690856] for the limiting logarithmic modulus gap. Its JSON output gives the outward bounds in millionths. The independent Python checker gives the stricter enclosure (0.69045218, 0.69045220) using a distinct tail bound and fixed-point power recursion. The direct quadrature is a floating-point cross-check.

The archive contains the computations for the limit in Theorem 1. The proof uses the published Davenport estimate and analytic arguments for the two limits. The scaling theorem has independent machine review. Human expert review and Lean kernel verification remain pending.
