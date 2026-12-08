# Finite verification replay

Use Python 3.14.4 and run these commands from the extracted archive root.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/stage2_replay.py
nice -n 10 python3 -I -B code/redteam2_spot.py
```

The first program checks signed permutation polarization for all 33 permutations through arity four and general augmentation polarization for two arity-two combinations in arity six. It also checks the balanced ambient singleton quotient dimensions through arity six. The independent program uses signed matrix columns with rational and modular elimination. It checks all-even unit membership, rank at the sufficient cutoff in four examples and the double-supercommutator lifting identity in 33 cases. The proofs in the paper establish the all-arity statements. The expected outputs and measurements are in `verification.txt`. The code is Apache-2.0.
