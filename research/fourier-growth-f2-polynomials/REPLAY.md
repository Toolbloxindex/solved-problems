# Independent Verification Replay

The bundled standalone Python 3 standard-library script `verify_fourier_growth_f2.py` (405 lines, zero floating-point operations, zero true-divisions, zero `assert` statements) certifies every rational threshold comparison, Newton-basis polynomial tail bound, affine matrix rank replay (`65,536` matrices), 4-bit cubic phase enumeration (`32,768` phases), 2-block size-3 cubic enumeration (`512` representatives), 3-bit restricted derivative identity (`55,296` derivatives), six-triple witness spectrum (`262,144` coefficients), and residue-conditioned Krawtchouk consistency check (`11,090` cells through $n = 40$).

## Cryptographic Checksums

- `paper.pdf`: `6f06568e1f80793c054a8f44790b0f991c97d2de18df582600b3e8b142cd4b2c`
- `verify_fourier_growth_f2.py`: `ea5a733ba31b4965ccffe6e094552ffe5a81c24c824a471ccf639c59c76c825c`

## Replay Command

Run in both standard mode and `-O` mode under a strict virtual-address-space cap:

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_fourier_growth_f2.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_fourier_growth_f2.py
```

## Recorded Independent Replay

- **Normal mode:** exit `0`, wall time `3.41s`, peak RSS `22.1 MiB` (`22,600 KiB`), output SHA-256 `2a94f4d326a297c53934e862181201cf2a2aac349162c8463ccacb7070458a10`.
- **`-O` mode:** exit `0`, wall time `3.34s`, peak RSS `22.0 MiB` (`22,524 KiB`), byte-identical output SHA-256 `2a94f4d326a297c53934e862181201cf2a2aac349162c8463ccacb7070458a10`.
