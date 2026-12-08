# Arithmetic replay

The three prime-order integer sieves enumerate the possible initial strings for the trace-product recurrence. The order-49 sieve uses subgroup sampling and enumerates affine and cyclotomic symmetry representatives. The GAP program exhausts the ordered-trace triples in the candidate characteristics. The proof in the paper establishes why these computations suffice.

Run `sha256sum -c SHA256SUMS` and then `nice -n 10 sh replay.sh` in the extracted arithmetic archive. The reference environment used Python 3.14.4 and GAP 4.15.1 on an Intel Core i5-10400. The integer replays may take several minutes. The shell script checks its output against the included exact transcripts. It accepts `PYTHON` and `GAP` to select the corresponding executables.

An independent AI reviewer reran the integer computation, separately implemented the finite-field exhaustion in Python, and obtained zero surviving triples. The written proofs and exact computations have received machine review. Human expert review and Lean verification are pending.
