# Reproducibility Guide: `moser-worm-two-hexagons-02439-02485`

## 1. Exact Zero-Float Verification (Primary + Clean-Room Blind Referee)

Requires POSIX shell (`fork`), Python 3.10+ (standard library only; zero external dependencies).

```bash
ulimit -v 1600000
bash verify/replay.sh
```

What this runs:
1. **Primary checker (`verify/certificate/replay.sh` -> `check.py`):** Four-process exact integer/Fraction/XZ replay of `E.xz` (`132,423` placement nodes, `74,544` reflected, `61,212` order splits, `723,328` leaves, `627,088` signed) and `S.xz` (`25,973` placement nodes, `0` reflected, `12,919` order splits, `142,785` leaves, `113,233` signed). Exits `0` in `~62 s` (`32,120 KiB` peak RSS).
2. **Independent clean-room blind referee (`verify/verify_moser_blind.py`):** Zero shared code or imports with `check.py`; independently checks both full trees plus `129/129` exact zero-float adversarial unit-length worms. Exits `0` in `~126 s` (`50,204 KiB` self RSS).

Expected output:
```text
Verified M_E < 2439/10000 = 0.243900
Verified M_S < 24849/100000 = 0.248490
```

## 2. Checksums (SHA-256)

- `verify/certificate/E.xz`: `b9c8f11893281c9fadb5e24a9e4d2e8f686940ef15a12ae46a25f5351b9e8104`
- `verify/certificate/S.xz`: `c4f9155e7dbca00dd2a8dc3344aae669160c561c13d7c5590a8947333d413fb6`
- `verify/certificate/check.py`: `95a5b63af4e4a2fb5191586da05100a948643e6ac1b133b56909f6ec823134fe`
- `verify/certificate/replay.sh`: `ff3b1dfcb8b91f845a6f45f8bae8612354d160bba7bec791ffb120566794f5b0`
- `verify/verify_moser_blind.py`: `8033731d0e0bc34aff84af641650e7a8bff2bf37cb156e582984645c6b660e0e`
- `verify/replay.sh`: `5729d4811e2145b310aba3c608bc146b297911b17bdeb38493ec9b8f5e65a58c`

## 3. Rebuilding `paper.pdf`

```bash
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
