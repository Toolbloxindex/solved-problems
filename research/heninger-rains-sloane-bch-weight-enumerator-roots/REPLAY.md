# Replay the verification

Extract the replay archive and run the following from the extracted directory.

~~~sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_evidence.py data/replay.jsonl
nice -n 10 python3 -I -B code/check_published.py data/replay.jsonl data/desaki-tables-4.2-4.4.tsv
CC=gcc bash code/replay.sh
~~~

The two Python checks use the saved exact enumerators and published coefficients. The full replay uses Python 3.14 and GCC 15.2 with a C17 Gray-code kernel. It also recomputes the length-128 rank-43 row, which took about seven minutes on an Intel Core i5-10400. The JSON Lines rows give the parameter pair, dimensions, degree bound and available exact weight vectors. The exact length-128 source input is Yoshihisa Desaki's dissertation, Chapter 4, Tables 4.2–4.4, pp. 32–33. [University of Osaka repository](https://ir.library.osaka-u.ac.jp/repo/ouka/all/1279/)

For the supporting Lean lemmas, use Lean 4.33.1 and a built Mathlib workspace at commit 0df444a360eaa60ab8c11dca51a86af692955474.

~~~sh
MATHLIB_WORKSPACE=/path/to/workspace LEAN_BIN=/path/to/lean bash code/check_lean.sh
~~~

The axiom audit is in data/lean-axioms.txt. The full proof in the paper is written and independently machine-reviewed. Human specialist review and a full Lean proof remain pending.

Lean library provenance: https://github.com/leanprover-community/mathlib4 (Apache-2.0).
