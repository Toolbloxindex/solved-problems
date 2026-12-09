# Verification replay

Unpack the replay archive from the Zenodo record. Use CPython 3.14.4 and GCC 15.2.0 to rerun both checks from the extracted directory.

```sh
sha256sum -c data/version-2.SHA256SUMS
bash replay-3.sh direct-sum
bash replay-3.sh two-word
```

The two commands compare counts and word-pair output with the archived values. They check finite domains. The paper gives the deductive proofs for the full stated ranges.
