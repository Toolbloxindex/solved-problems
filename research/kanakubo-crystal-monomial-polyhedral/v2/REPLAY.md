# Verify the bounded computations

Extract the replay archive and check its manifest with `sha256sum -c SHA256SUMS`. Run the following commands with Python 3.14.4 from the extracted directory.

```sh
nice -n 10 python3 -B code/mesh-quotient-check.py | cmp - data/mesh-quotients.txt
nice -n 10 python3 -B independent/check.py | cmp - independent/check.log
```

The first command compares the original path-quotient and folding checks against the expected plain-text output. The second runs the independently written rank and folding checks. The written proof in the paper establishes the equality at every height. Human specialist review and Lean kernel verification remain outstanding.

The finite simple type enumeration is available in the first edition's replay archive, with commands in its Appendix A. [First edition, Theorem 1 and Corollary 2](https://doi.org/10.5281/zenodo.24981059)
