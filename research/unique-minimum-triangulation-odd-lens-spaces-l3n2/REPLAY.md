# Replay the finite checks

From the extracted archive or the GitHub paper directory, verify the sources and run the standard-library check using Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check.py > core.actual
diff -u expected/core.txt core.actual
```

With Regina 7.4.1 importable, run the independent implementation and the expanded-model check. For the latter, obtain the closed orientable census through eleven tetrahedra from the [Regina data page](https://regina-normal.github.io/data.html). The source file is [closed-or-census-11.rga](https://regina-normal.github.io/census/closed-or-census-11.rga).

```sh
nice -n 10 python3 -B code/independent.py > independent.actual
diff -u expected/independent.txt independent.actual
nice -n 10 python3 -B code/check.py --regina --census closed-or-census-11.rga > expanded.actual
diff -u expected/expanded-and-census.txt expanded.actual
```

The standard-library replay verifies the face maps, path transitions and finite gluing enumeration. The independent implementation derives the local face maps and computes edge equivalences directly in Regina. The expanded-model check compares the closed samples with the integral homology formula and verifies the two previously known census cases. The paper gives the topological reduction and unbounded implications in writing. The full proof has independent AI review. Lean formalization and human specialist review are pending.

Tomás Correia takes responsibility for the content as published. Codex (OpenAI GPT-6) assisted the mathematical derivation, writing, source checks and code. An independent Codex session audited the mathematics and wrote the separate replay. A further Codex session prepared the publication. Text is CC BY 4.0 and code is Apache-2.0.
