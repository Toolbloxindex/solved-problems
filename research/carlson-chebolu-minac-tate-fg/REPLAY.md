# Exact verification calculations

The written proof covers all degrees. These Python 3.14.4 checks use exact arithmetic over the field with two elements. Run them on Linux with a Bourne-compatible shell from the extracted archive.

```bash
set -o pipefail
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B check_pairing.py | cmp - pairing-check.json
nice -n 10 python3 -I -B redteam_tensor.py | cmp - tensor-check.txt
```

The first computation uses normalized bar cochains to check evaluation ranks for the second inverse syzygy of the trivial module over the Klein four group. The JSON gives right dimensions and joint cup ranks for left degrees 1 and 2 and right degrees 1 through 3. The second computation uses a tensor product of cyclic resolutions. Its text certificate reports right dimensions and ranks for left degrees 1 through 4 and right degrees 1 through 6, for the shifted module and the module induced from a cyclic direct factor. The computations agree on the shifted module in the overlapping degrees. The paper explains the checks and the scope of the written proof. Human specialist review and Lean verification are pending.

OpenAI Codex (GPT-6, December 2026) produced the bar check. A separate Codex session produced the tensor check during independent AI mathematical review. The documentation is CC BY 4.0. The Python scripts are Apache-2.0.
