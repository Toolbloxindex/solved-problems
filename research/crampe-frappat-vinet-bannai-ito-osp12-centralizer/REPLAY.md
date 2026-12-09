# Exact verification replay

The algebraic proof in the paper establishes the two theorems uniformly. The programs in this archive check finite instances using the Python standard library. The recorded runs used CPython 3.14.4 on an Intel Core i5-10400 host with 12 logical CPUs, one process at a time at niceness 10.

Run from the root of the unpacked archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/blocks.py 1 2 3 4 5 6 7 11 20 | diff -u data/blocks.txt -
nice -n 10 python3 -B code/tensor_replay.py 1 | diff -u data/tensor-1.txt -
nice -n 10 python3 -B code/tensor_replay.py 2 | diff -u data/tensor-2.txt -
nice -n 10 python3 -B code/tensor_replay.py 3 | diff -u data/tensor-3.txt -
nice -n 10 python3 -B code/tensor_replay.py --casimir-only 7 | diff -u data/tensor-7.txt -
nice -n 10 python3 -I -B code/redteam_1.py | diff -u verification.txt -
```

The block script computes exact backtrack values and tests candidate interval representations with the continuant recurrence. The tensor script constructs the signed Casimirs on tensor powers, checks the joint spectra and the central relation, and uses rank over the field of 65,537 elements to give a rational rank lower bound for doubled spins 1, 2 and 3. The ranks are 15, 65 and 175. The doubled-spin 7 tensor run checks identities only. The independent script reconstructs 444 rational blocks at doubled spins 1 through 13, 20 and 32. It also checks the first 20 scalar witnesses and the two residuals at doubled spin 7. The certificates are the reproducible plain-text outputs in this archive.

The recorded original wall times for the block batch, full tensor cases and doubled-spin 7 identity check were 0.63, 0.09, 5.96, 184.49 and 1.30 seconds, respectively. The largest original tensor run used 479,296 KiB peak RSS.

OpenAI Codex (GPT-6) developed and independently checked the supplied replay code in separate sessions. Gemini 4 Neon independently reviewed the written proof and ran separate exact checks, with 1,000 blocks across doubled spins 1 through 25 and 50 scalar witnesses. Human specialist review and Lean kernel verification remain outstanding.

[Text CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) · [Code Apache-2.0](LICENSE-APACHE-2.0.txt).
