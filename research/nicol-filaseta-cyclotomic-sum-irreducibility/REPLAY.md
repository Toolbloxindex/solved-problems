# Replay the modular certificate and the collision checks

The proof uses the irreducibility over the rationals of the 105th cyclotomic polynomial plus one. The supplied Python program constructs the cyclotomic polynomial by exact division and computes distinct factor degrees modulo 3 and 11. The independent program uses triangular inversion of the signed divisor product and Berlekamp's algorithm. Both recover the degree profiles (20, 28) modulo 3 and (1, 4, 6, 37) modulo 11. The allowable proper smaller factor degrees have empty intersection.

The supplied program also expands both divisor products for the 2,300 ordered-by-size triples of odd primes at most 101. The independent program checks 6,878 triples, including prime neighbors of the equations in the paper. These tests complement the symbolic collision classification and its cutoff.

Use Python 3.14.4 and run from the extracted archive.

```sh
sha256sum -c SHA256SUMS
sh replay.sh
```

The commands compare the new outputs with the archived JSON and text. The exact calculations took under one second each on an Intel Core i5-10400.
