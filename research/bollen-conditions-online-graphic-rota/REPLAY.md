# Verify the rank-five online graphic Rota computation

The archive contains the certificate, generator, two separate C++ solvers/checkers,
Python audits, the reviewed result and independent review, and the original logs.
Extract it into an empty directory and run `bash replay.sh`. The script needs a
C++20 compiler, Python 3, Zstandard and GNU coreutils. Expect 101,905 exact
outcome comparisons and seven adaptive losses that pass all three tests.

The raw certificate is 53,990,137 bytes with SHA-256
`f63b187e58a9d43306bb4b42a9362600487ff97120c6a045214a73c8fe1acfcd`.
The header is the ASCII line `ROTA-ONLINE-5-v1` with LF. See `STAGE-3.md`
for the binary fields and exact replay model, `BOLLEN-CONDITIONS.md` for the
claims, and `REDTEAM-3.md` for the independent review and its limits.

To regenerate, compile `code/online5_generate.cpp` using `g++ -std=c++20 -O3`
and run the resulting executable with the desired output path as its argument.
The two checkers accept the raw certificate. The lift is proved in writing
and the Python scripts spot-check finite examples. Code is Apache-2.0 and
text is CC BY 4.0. The evidence is machine-reviewed only.
