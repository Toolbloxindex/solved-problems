# Reproducibility Guide: `grothendieck-real-17740`

## 1. Exact Zero-Float Verification

Requires POSIX shell and Python 3.10+ (standard library only; zero external dependencies).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Primary exact dyadic-interval verifier (`verify/certificate/replay.sh`):** 3 workers, `H = 2^288` integer intervals, verifies `575` Gaussian panels, `18` fibre caps (`880` plans), `197` continuum segments, and `106,932` strictly positive rational Schur-complement pivots. Exits `0` in `~98.68 s` (`419,448 KiB` peak RSS).
2. **Independent clean-room blind referee negative controls (`verify/verify_kg_blind.py --controls-only verify/certificate`):** Zero shared code, `H = 2^384`, `10/10` adversarial controls rejected in `~8.99 s`.
   - Full single-process blind verification (`1,282.74 s`, `141,180 KiB` RSS): `python3 -I -B verify/verify_kg_blind.py verify/certificate`.

Expected output:
```text
PASS  K_G(real) >= 62500/35231 > 1.774005847123272
```

## 2. Checksums (SHA-256)

- `verify/certificate/main.py`: `1b323abcfe6dd9152557763d8543fa3643b3209a1e3b036701d5a88b6df34ada`
- `verify/certificate/exact.py`: `4a6b83b11ab79356cd4178cb028d7415868db1335ef1ddec3a3d5f4d699bcd3e`
- `verify/certificate/fibres.py`: `4cb5cce663a9dcfa2da2c1f9879b2b7f45879687ccf28772a098b9e9bee05aeb`
- `verify/certificate/game.py`: `66bb19f7506bb3d9f34b5fb2d5e2b9dca6144ba22836f92b77b12e21b5dfe2bb`
- `verify/certificate/grid.py`: `de4befbaf1e1d6035b2683032889497ddfe52cdc53857103003f0a5d9c3345a6`
- `verify/certificate/rows.py`: `fde9163fc3d8bc20bc15d5e15c708587873ff81baa81aca3b194eb5102174b12`
- `verify/certificate/cover.txt`: `ed40d198f29dc56589651952fbbc934d1d452eb72879f38ea9c4249d67b8ab6c`
- `verify/certificate/replay.sh`: `22b99757f9703b097c6fe6f1f33ff9b1fe6135dcaa3d630c025ec582121fe94c`
- `verify/verify_kg_blind.py`: `7f801c68de02bcb86d54850d00ad2fa5f3ed0c71d303b513be3ca31ed2f3eb09`
- `verify/replay.sh`: `8ec45cefa8e02e98afbeb877c98b8a14699fe75be375d0a3fd8ef5e9f98c6846`

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
