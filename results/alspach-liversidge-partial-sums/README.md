# Distinct partial sums for ten elements of an abelian group

## In brief

Given ten distinct nonzero elements of a finite abelian group whose total is nonzero, can we order them so that the running sums, including the starting sum zero, never repeat? A repeat occurs exactly when the consecutive block between two running sums adds to zero.

The proof starts with an order of nine elements supplied by Alspach and Liversidge. The tenth element can block every simple insertion. For example, modulo $35$, start with $(23,5,21,6,7,10,22,19,24)$ and try to insert $27$. Two zero-sum blocks cover all ten insertion positions. Swapping $22$ and $19$ and then appending $27$ gives eleven distinct running sums. The certificate checks all possibilities by testing complete interval lists and exact integer identities.

This independently verifies the known nonzero-total size-ten case for every finite abelian group. For zero total, the original nine-element result gives a cycle by deleting any element and appending it after ordering the rest. The general conjecture also asks about larger sets. [Alspach–Liversidge, Research Problem 1.2 and Corollary 5.2](https://doi.org/10.26493/2590-9770.1291.c54)

## What this settles

Every set of ten distinct nonzero elements of any finite abelian group with nonzero total has an ordering whose eleven partial sums, including the empty sum, are pairwise distinct, with larger sets outside the certificate’s scope.

## Why it matters

Focused contribution

This independent certificate lets a reader replay the ten-element case using only Python and exact integer arithmetic, including in groups with torsion.

## Proof and replay

[PROOF.md](PROOF.md) gives the argument and certificate format. Run `python3 -I verify.py` with the twelve flat certificate files in the same directory. The standard-library checker uses exact integer arithmetic and ends with `PASS` after checking the empty root of the certificate.

Zexin Lin’s 28 November revision states a stronger result for sets of size at most twelve in Theorem G and treats ten elements in §11.2. Costa, Della Fiore, Fontana and Vena previously claimed a bound of twenty. Lin discusses gaps in their search code in §14. We release a separate verification of the ten-element case with nonzero total. The proof and review below cite the November 27 version of Lin’s paper, whose section numbers have since changed. [Lin, Theorem G and §§11.2, 14](https://aixiv.online/pdf/2611.03107) · [Costa et al., Theorem 1.4](https://arxiv.org/html/2603.20961v1)
