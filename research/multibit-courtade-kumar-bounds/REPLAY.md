# Exact-Arithmetic Replay Log: `multibit-courtade-kumar-bounds`

- **Verifier:** `verify_multibit_ck.py`
- **SHA-256 (`verify_multibit_ck.py`):** `7e92866e79ec089344660562b7bf903f658d28a90d7bb817ae8fb5294bc4a548`
- **SHA-256 (`paper.pdf`):** `b52031098449233acd13d9291e4919e5c9a26c957ee6b509f60ae95c739d2f4e`
- **Imports:** `fractions`, `functools`, `math` (Python standard library only)
- **AST audit:** `0` floating-point/complex literals, `0` `ast.Div` nodes, `0` `ast.Assert` nodes

## Isolated Replay Commands

```bash
unset PYTHONPATH
prlimit --as=235000000:235000000 python3 -I -B verify_multibit_ck.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_multibit_ck.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum out_normal.txt
```

## Verified Output (317 bytes, byte-identical in normal and `-O` modes)

- **SHA-256 (`stdout`):** `e9b860588d2b6c34d185bd9528c66d521cf0fc04c40fddae9fa972f796362781`
- **Runtime / Peak RSS:** ~`2.0 s` wall, `< 40 MB` peak RSS under `235 MB` `RLIMIT_AS`

```text
Scalar and scale comparisons passed
Boxes 11 12 certified frequency intervals 505
Level-one gap outside concentrated case 1/20000
Gaussian 32 upper bound 47/10
Gaussian 64 upper bound 29/5
Gaussian 128 upper bound 349/50
Halfspace millionth bins 636619 1615711 2712043 3872013 5072454 6301028
All exact checks passed
```
