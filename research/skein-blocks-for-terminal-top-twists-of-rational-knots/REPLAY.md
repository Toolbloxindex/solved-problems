# Finite checks for the terminal-twist theorem

The proof in the paper establishes the all-colour, all-genus result. These scripts reproduce exact rational and modular checks at the inputs specified in the code. Run from the unpacked replay directory with CPython 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -IB code/terminal_twist.py
nice -n 10 python3 -IB code/independent.py
```

Compare the two outputs with `data/terminal-checks.txt` and `data/independent-checks.txt`, respectively. The scripts use only Python's standard library. The second implementation builds the witness matrices independently and uses a cabled Hecke Markov trace for its positive-side controls. These finite checks received independent AI mathematical review. Human expert review and Lean kernel verification are pending.

The original replay code is licensed under Apache-2.0.
