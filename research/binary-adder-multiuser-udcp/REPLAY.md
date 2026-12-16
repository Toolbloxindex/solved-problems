# Reproducibility and Replay Guide (`binary-adder-multiuser-udcp`)

## Exact Zero-Float Verification

```bash
sha256sum verify_bac_udcp.py
# Expected: 152b613344322ca4be9e0a5c9269e055f04305b4e100b2bdce9398a9e047238d

prlimit --as=235000000:235000000 python3 -I -B verify_bac_udcp.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_bac_udcp.py
```

Expected output: `553369 checks, 0 failures`, peak RSS `~59 MiB`, wall time `~3.8s`.

## PDF Compilation

```bash
pdflatex -interaction=nonstopmode paper.tex
pdflatex -interaction=nonstopmode paper.tex
```
