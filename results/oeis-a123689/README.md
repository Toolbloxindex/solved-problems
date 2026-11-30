# Exact minimum lattice-point counts for diameters 21 through 40

## In brief

Translate a closed disk of a given diameter across the square lattice. How few lattice points can it cover? For diameter $21$, a rational center gives a disk covering exactly $332$ points. A subdivision of the space of centers proves that every disk of diameter $21$ covers at least $332$ points. The same method certifies each of the twenty values proposed by Jean-François Alcover in [OEIS A123689](https://oeis.org/A123689).

## What this settles

The proof gives the minimum number of square-lattice points covered by a closed disk for every integer diameter from $21$ through $40$, settling all twenty of Alcover’s proposed values.

## Why it matters

Focused contribution

A Lean certificate independently verifies twenty values previously obtained by an exact arc sweep, using a subdivision of the space of disk centers.

## Prior work and attribution

Alcover proposed the values in January 2018 from a search over a grid of centers. Martin Fuller published all twenty values as part of a [table through diameter 1000](https://oeis.org/A123689/b123689.txt) in July 2026. [Fuller’s C program](https://oeis.org/A123689/a123689.c.txt) sweeps circular arcs with exact quadratic expressions and certified ball comparisons, adapting the approach described by [Bradley Klee](https://github.com/bradleyklee/Artifacts/tree/main/20-points-contained). [OEIS A356435](https://oeis.org/A356435) records the equivalent radius-squared formulation. The contribution here is an independently kernel-checked proof by rectangle subdivision for the twenty specified diameters. Credit for proposing the values goes to Alcover, and credit for the earlier exact computation goes to Fuller.

The Toolbloxindex factory generated and formalized this independent certificate with GPT-6.2 Sol assistance. The release edition adapts the imports and module layout for replay, scopes two tactics to goals that require them, and replaces the statement placeholder with the same explicit theorem type in the proof module.

## Proof and replay

The [proof explanation and reproduction instructions](PROOF.md) accompany the complete Lean sources. The final declaration is `OMA.solution` in [LatticeDiskProof.lean](LatticeDiskProof.lean), and the [verification manifest](LeanVerification.json) gives the module order.
