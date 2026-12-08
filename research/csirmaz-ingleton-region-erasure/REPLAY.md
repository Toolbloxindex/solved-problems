# Verification replay

Run the following from the extracted replay archive.

```sh
sha256sum -c SHA256SUMS
python3 -I -B code/verify.py
```

The Python standard-library script checks the factored mixture identity on 250 rational probability tables and the independence and conditional masses of the two-copy witness. Entropy calculations on those samples use floating point. The result follows from the written proof.
