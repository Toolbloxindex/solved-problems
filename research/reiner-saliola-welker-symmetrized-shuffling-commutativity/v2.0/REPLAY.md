# Verify the arithmetic certificates

The verification appendix names each computation, its mathematical role and its command. Extract the companion archive and run `sha256sum -c SHA256SUMS` from its root before running the commands. The archive contains the Python sources and exact output. The scripts use standard-library integer and rational arithmetic and were checked under Python 3.14.4 on Linux x86-64.

The direct enumeration and the archived finite tests corroborate the written arguments. The paper also records the exact finite square tests used as part of the proof and explains how the degree bounds and square estimates supply the unbounded conclusions.
