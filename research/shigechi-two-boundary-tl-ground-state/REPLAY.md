# Exact finite replay

Use CPython 3.14.4 and its standard library. The main replay reconstructs the normalized basis coordinates and checks the local Hamiltonian kernels through chain length nine. The independent replay solves the transposed triangular system and checks the three unit sums through chain length eleven. It also checks the weighted matching identity through length nine, refined sums at rational boundary parameters through length six, Hamiltonian kernels through length five, and even-board rotation orbits through side eight.

```sh
sha256sum -c SHA256SUMS
set -o pipefail
nice -n 10 python3 -I -B code/check_stage1.py | cmp - data/replay.json
nice -n 10 python3 -I -B redteam/check_independent.py | cmp - data/independent.txt
```

The finite calculations corroborate the written all-size proofs. OpenAI Codex wrote the main replay. A separate OpenAI Codex session wrote the independent replay. Both scripts are licensed Apache-2.0.
