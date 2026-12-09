# Verification replay

Unpack the replay archive and run `sh replay.sh` from its root. The script checks the file manifest, exact rational bounds, an independently assembled dense Bell operator, analytic thresholds, dual tightness and numerical extrema of the shifted diagonal polynomial. The floating-point diagnostic output can vary slightly across platforms.

The reference replay uses Python 3.14.4 and NumPy 2.3.5, with a single BLAS thread. The rational checker uses only the Python standard library. The paper gives the analytic proof for all even party counts. The replay figures are supplementary and do not require Lean.
