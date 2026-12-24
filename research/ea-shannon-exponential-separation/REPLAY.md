# Verification and Deterministic Replay

This directory contains the standalone LaTeX source (`paper.tex`), compiled PDF (`paper.pdf`), and a zero-float exact-arithmetic verification suite (`verify/`) certifying every finite algebraic identity, Krawtchouk spectral computation, Karamata prefix-sum majorization check, strongly regular graph parameter screen on $|V| \le 111$, and concrete integer witness reported in the paper.

## One-Command Replay

Run from the repository root or from this directory:

```bash
bash verify/replay.sh
```

`verify/replay.sh` runs both independent exact verifiers under normal mode and `python3 -O` mode inside a strict `235 MB` virtual-memory limit (`prlimit --as=235000000:235000000`) and checks that normal and `-O` stdout are byte-identical:

1. **`verify/verify_ea_shannon_op.py`** (primary exact rational verifier, pure Python stdlib, zero floating-point arithmetic): checks exact Krawtchouk spectra and closed-form $\vartheta(H_{n,d})$, Theorem 2 Karamata prefix sums ($S_k(B) > S_k(A)$ for $3 \le k \le 19$, min gap $4/45$) and exact finite witnesses ($H_{16,6}$, $G_m = H_{10m,2m}$ for $1 \le m \le 12$ at $p = 1, 2, 3$), Theorem 3 ($G_{109} = Q^-(5,3) - K_3$ exact inequality $327^2 \cdot 21 = 2245509 < 2337841 = 1529^2$), Example 5.2 ($\overline{S_{27}}$ at $p = 1/3$), Theorem 6 superdense coding ($O(\mathbb{C}I_k) = k^2$), and Bose-Mesner SRG screening.
2. **`verify/verify_ea_shannon_blind.py`** (clean-room independent verifier, zero imports, zero floats, zero `ast.Div`, zero `assert`): independently re-derives and checks every exact certificate from scratch, exhaustively screens all `154` integer-eigenvalue and `27` conference SRG parameter sets on $|V| \le 111$, and runs `7/7` negative-control corruption tests (`10` sub-cases) confirming every corrupted regime is rejected.

## SHA-256 Checksums

| File | SHA-256 |
|---|---|
| `verify/replay.sh` | `484a4f545c31a75889d03dce39e2589f1dd10d67737caaf4324992691afc3bc1` |
| `verify/verify_ea_shannon_op.py` | `630940a2d00ce168e8dc3020adc8a510742c5f3d233c49d925007e735e720f3d` |
| `verify/verify_ea_shannon_blind.py` | `52694534a64d35f30a60a3588585abfcf88ba872790a5c83782677215656ba68` |
| `paper.pdf` | `88ee00f39d1e521c00558a7c8964b9bfaa9e99770b3d6855da08c22d072145fc` |
