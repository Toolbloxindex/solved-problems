# Reproduce the enumeration and invariant checks

Use a C and C++20 compiler and Python 3. The original run used GCC 15.2.0 and Python 3.14.4 on an Intel Core i5-10400. The seventeen-crossing generator and filter took about 196 seconds of wall time and 237 seconds of CPU time. Each pipeline uses two compute processes.

Get [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/plantri58.tar.gz) from its maintainers. Extract this replay archive and run from its root.

```sh
bash replay.sh /path/to/plantri58.tar.gz
```

The script verifies the dependency and archive contents, generates the simple spherical quadrangulations, and compares the two readings of the critical-endpoint test in (R4). The scans visit 72,791,045 shadows. The sole two-crossing shadow is excluded by Definition 2.7 in Riley and Taylor's paper. At three through sixteen crossings no patch-only assignments pass. At seventeen crossings there are twenty assignments on eighteen maps. The Python checks reproduce the invariant tables and exclude the unknot and Seifert cases.

Each witness row gives the plantri ordinal, then the partner dart for each dart, then the accepted `mask:swap` pairs. Crossing `v` has cyclic darts `4v` through `4v+3`. Starting with overstrand parity zero at crossing zero, propagate alternation along edges. Flip all parities when `swap` is one and flip the crossings indicated by the mask. The JSON Lines files give determinant, linking and bracket data. Bracket keys are integral exponents. The check omits timing fields when comparing the invariant tables.
