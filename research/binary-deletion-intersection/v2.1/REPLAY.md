# Verification and replay

Machine-reviewed only. OpenAI Codex (GPT-6) developed and revised the mathematical arguments, implemented the exact computations and prepared the exposition. Separate AI sessions reviewed the written proofs. A different model family independently re-implemented the loss graph from the written description and ran an exhaustive C++ census for lengths 13 through 15. Human expert and Lean verification are pending.

Run the following from the extracted source directory. The recorded checks used Python 3.14.4 and GCC 15.2.0. All checks use exact integers, binary strings and bitsets.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -B code/stage2_saturated.py
nice -n 10 python3 -B code/stage2_independent.py
nice -n 10 python3 -B redteam-2/check.py
nice -n 10 python3 -B code/verify_transfer.py
nice -n 10 g++ -O3 -std=c++20 code/census.cpp -o census
for n in 13 14 15 16 17 18
do
    nice -n 10 ./census "$n" 5
done
nice -n 10 ./census 14 6
mkdir previous
tar -xzf previous-version-sources.tar.gz -C previous
(cd previous && sha256sum -c SHA256SUMS)
nice -n 10 python3 -B previous/code/boundary.py
nice -n 10 python3 -B previous/code/verify.py
nice -n 10 python3 -B previous/redteam-1/independent.py
sha256sum -c data/stage3-SHA256SUMS
bash code/stage3_replay.sh
bash code/stage4_replay.sh
bash code/stage5_replay.sh
nice -n 10 g++ -O3 -std=c++20 code/fixed_offset_cross_check.cpp -o offset-check
nice -n 10 ./offset-check > fixed-offset-check.txt
cmp data/fixed-offset-cross-check.txt fixed-offset-check.txt
```

The reachable graph has 12,064 vertices within charge 106. Of these, 338 vertices and 438 arcs are viable. The two enumerators give 896 ordered pairs of lengths 13 through 40. The differences from the witness polynomial have frequencies 336, 224, 224, 4 and 108 at differences −8, −7, −2, −1 and 0, respectively. The enumerators and the rightmost recount agree on the SHA-256 digest `e534e166fcd9e5bf275ca6fbab79099321e7aa7c58d19c9d6f7442b3f0a36b3a` of the sorted ASCII lines `x y I5` with terminating newlines. The independent re-implementation reported the same graph counts, histogram and digest. Its exhaustive C++ run reproduced the three smallest radius-five census values. Compare the included replays to `data/stage2-saturated.txt`, `data/stage2-independent.txt` and `redteam-2/check.txt`.

The radius-five census outputs are 155, 230, 324, 438, 572 and 726, in ascending length order. The supplementary census is 221 at length 14 and radius six. The two boundary checks in the preceding supplement agree on the 1,024 ordered boundary pairs and the cutoff counts 155 and 221. The transfer control in `data/transfer-check.txt` checks the extension on exact finite examples, the three cutoff ties in §3.4 and the five alternating 2-cycles in the viable graph.

The offset replays regenerate the finite certificates used in Appendices A–C. Each compares either all output rows or digests of the full retained word and pair lists. Appendix C also identifies the separate C++ check of the boundary counts and selected small lengths.

See [the article build instructions](BUILD.md) for the LuaLaTeX commands.

Article text and PDF are licensed CC BY 4.0. Code is licensed Apache-2.0.
