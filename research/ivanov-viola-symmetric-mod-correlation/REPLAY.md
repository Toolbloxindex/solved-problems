# Finite verification replay

The written proof covers every positive multiple of thirty. The Python check uses only the standard library. It compares all five single-change residue scores and the two competing even patterns at dimensions 30, 60, ..., 300. For dimension eight, it computes the degree of the witness and enumerates all 256 symmetric even truth tables. The scores use exact integer coefficients of 1 and the square root of 5 for twice the squared unnormalized complex sum. The two exact scores differ by 210 minus ten times the square root of 5.

From the extracted archive, run with Python 3.14.4:

```sh
sha256sum -c SHA256SUMS
python3 -I -B code/verify.py
```

Compare the mathematical output with `data/verification.txt`. Runtime can differ. The code is Apache-2.0 and the accompanying text is CC BY 4.0.
