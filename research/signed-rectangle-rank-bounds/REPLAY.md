# Independent Verification Replay

The bundled standalone Python 3 standard-library script `verify_srr.py` (502 lines, zero floating-point operations, zero true-divisions, zero `assert` statements) certifies every finite check in the paper: the 386-point rank-11 hyperplane gadget and all 12 allowed Boolean linear forms, the exact small-rank dictionary exclusions and exhaustive closed-table censuses for ranks 3, 4, and 5 (`2`, `14`, and `209` final tables, plus all single deletions at ranks 3 and 4), Lindström detecting matrices through $h = 5$, benchmark full-rank matrices, odd-parity tensors through order 8, and sample grid partition identities for the Cartesian row-power dichotomy.

## Cryptographic Checksums

- `paper.pdf`: `2fb95c9e629721fae73523f302c9603587b34693c7e534e4ed8d380710879ce6`
- `verify_srr.py`: `776de80076d8e18ee6b7a74b1afdd65cebc644521ee4370f8ae27bb05a2bf93e`

## Replay Command

Run in both standard mode and `-O` mode under a strict virtual-address-space cap:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_srr.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_srr.py
```

## Recorded Independent Replay

- **Normal mode:** exit `0`, wall time `7.12s`, peak RSS `18.1 MiB` (`18,556 KiB`), output SHA-256 `de05b5bc4ce603ac681e7b2337433ea0ab1054c01f7662a65b98ae10975915b6`.
- **`-O` mode:** exit `0`, wall time `7.16s`, peak RSS `18.5 MiB` (`18,916 KiB`), byte-identical output SHA-256 `de05b5bc4ce603ac681e7b2337433ea0ab1054c01f7662a65b98ae10975915b6`.
