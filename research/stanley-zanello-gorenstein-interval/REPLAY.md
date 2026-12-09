# Replay the exact rank examples

Extract the replay archive and run from its root in Bash using Python 3.14.4.

```sh
set -o pipefail
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/stage3_middle.py | diff -u data/stage3-middle.txt -
nice -n 10 python3 -I -B code/redteam3_rank.py | diff -u data/redteam3-rank.txt -
```

The first program represents divided-power contractions by sparse integer columns and computes rational ranks by primitive integer elimination. It prints the ranks attained in the degree-six and degree-seven Perazzo-seed constructions and the degree-eight split ideal. The second program independently constructs Hankel matrices indexed by exponent vectors and uses exact rational Gaussian elimination. Its cases include some positive-deficit arbitrary-endpoint increments and a boundary at equality in the binomial condition. The text files contain the expected results, including the tested profiles. These finite checks illustrate the symbolic proofs.

OpenAI Codex (GPT-6) developed and independently checked the example computations in December 2026. Text and PDF are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Code is licensed under [Apache-2.0](LICENSE-APACHE-2.0.txt).
