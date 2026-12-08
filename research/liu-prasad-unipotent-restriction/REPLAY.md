# Exact arithmetic checks

Unpack the verification archive and run `sh replay.sh` with CPython 3.14.4.
The commands use one computation at a time at niceness 10. The archive's
SHA-256 manifest checks source and output bytes. The replay compares JSON and
JSONL for the controls, the prime-field unitary and similitude multiplicity
censuses and the symplectic subgroup inventory.

The independent checks use direct orthonormal-basis enumeration for the
unitary quotient at q = 2, exact Fourier summation of a separately entered
Siegel multiplicity row at q = 3, dual restriction fibers at q = 9 and fixed
cosets at q = 5. They share Cohen's published character-table data for the
q = 3 calculation. The mathematical article gives the general proofs.

Inputs include [Orevkov, Tables 3.1–3.2 and §§3.1, 4.1](https://www.numdam.org/articles/10.5802/afst.1371/)
and [Cohen, Proposition 3.1 and Table 1](https://ems.press/content/serial-article-files/52071#page=4).
AI assisted with the proof and both implementations.
