# Replay the exact Python checks

The proof in the paper is uniform in the odd field size. The archive checks
the root-lattice calculations and small abstract torus extensions with exact
integer arithmetic. It uses Python 3.14.4 and its standard library.

Run from the root of the unpacked replay archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_root_action.py > root-action.txt
nice -n 10 python3 -I -B code/check_rank_four.py > rank-four-check.txt
nice -n 10 python3 -I -B code/redteam_sections.py > redteam-sections.txt
cmp root-action.txt data/root-action.txt
cmp rank-four-check.txt data/rank-four-check.txt
cmp redteam-sections.txt data/redteam-sections.txt
```

The root-action program checks the saturated lattice of the connected central
torus and the interchange bases. The extension program checks both
inversion-lift squares at five moduli from 4 to 64. The independent program
enumerates subgroups and computes Frattini quotients for both squares at
moduli 2, 4 and 8. Its run took 3.68 seconds elapsed on an Intel Core i5-10400
under x86-64 Linux. The plain-text outputs are the expected replay format.
The programs do not calculate any E₈ decomposition matrix. The written
proof and block-theoretic source inputs are in the paper.

The original and independent programs were developed with OpenAI Codex (GPT-6).
The written argument received independent AI review. Human specialist review
and Lean kernel verification are pending.
