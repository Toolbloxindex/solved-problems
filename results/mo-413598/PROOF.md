# Viewing an algebraic subset through hyperplane sections

If every hyperplane section of a path-connected subset of complex projective space of dimension at least three is a degree-$k$ hypersurface, the subset is a degree-$k$ hypersurface.

## Proof

Use affine charts of complex projective space and represent the given sections by polynomials of degree $k$. On common planes their restrictions have the same zero sets. Normalizing the irreducible factors on generic lines lets the proof compare degrees and multiplicities and glue the section data to one polynomial. In particular, monic factors on generic lines lift to global factors; a line avoiding each finite list of bad specializations detects any missing or extra factor. The reconstructed affine equation and the same construction at infinity give a homogeneous equation of the required degree, with zero locus exactly the original set.

The official LeftToSolve checker verified the [complete Lean proof](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030005/results/mo-413598) at revision `3232ab30ecb22c139cfa0421e7a9b2a5b647c517`. Found with AI assistance and verified in Lean 4. [Source problem](https://mathoverflow.net/questions/413598).
