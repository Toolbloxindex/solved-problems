# Replay the verification checks

The proof of the Brunn–Minkowski inequality for planar ellipse pairs is analytic. These checks cover an exact strict-inequality example and independent numerical comparisons of formulas and algorithms.

From the extracted replay archive, run `bash replay.sh` with Python 3.14 and NumPy 2.3.5. The script checks the SHA-256 manifest, then runs the integer rounding certificate for perpendicular unit segments at exponent one half. It compares the rational energies and the capacity margin exactly. Its two floating-point checks compare the angular and beta integrals and compare dense with Fourier-transform matrix products. Numerical values are compared to the supplied reference outputs with tolerances. The archived runs used Linux on an Intel Core i5-10400.

The independent proof audit was performed by Gemini 4 Neon. It used separate numerical tests of the interval and ellipse potentials and the shape-matrix inequality. The archive reruns the original campaign checks. Human specialist review and Lean kernel verification are pending.

Text is licensed under CC BY 4.0. Code is licensed under Apache-2.0.
