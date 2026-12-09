# Verification replays

Run from the root of the unpacked archive. The first three commands use Python's standard library. The Jacobi scripts were replayed with NumPy 2.3.5. All five used Python 3.14.4.

    nice -n 10 python3 -IB code/reciprocal_kernel_checks.py
    nice -n 10 python3 -IB code/certify.py
    nice -n 10 python3 -IB code/redteam_check.py
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB code/shifted_jacobi_check.py
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 nice -n 10 python3 -IB redteam-2/check.py

The symbolic and arithmetic checks complement the written proofs. The contour and Jacobi comparisons are floating-point diagnostics. Check file integrity by running sha256sum -c SHA256SUMS.
