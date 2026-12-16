# Reproduction Receipt: `pcsf-below-two-approximation`

## Verifier Metadata

- **Script:** `verify_pcsf_below2.py` (1,261 lines, Python standard library `ast`, `collections`, `fractions`, `hashlib`, `itertools`, and `random` only; 0 float literals/conversions, 0 `ast.Div` true divisions, 0 `assert` statements; runs 100% standalone in any directory)
- **Script SHA-256:** `4d34bd9ca8618362cee2ea3e9eee9f5cf266b2c667f00e6006c2f757509f7d85`
- **Stdout SHA-256:** `a93ac62be285b39e8c72aa729ea41744d655fbef9f95ad740b1513231a66b8a5`
- **Case Digest SHA-256:** `34237b49abebc27a3d2b8440d7f5f77cbb9c0788f84b115572e275fcd5ce1497`
- **Preprint PDF SHA-256:** `b334b53113d09f626a01821560985e02e6094566fb151e32d671cbb5dd64e301`

## Reproduction Commands

```bash
prlimit --as=235000000:235000000 python3 -I -B verify_pcsf_below2.py
prlimit --as=235000000:235000000 python3 -I -B -O verify_pcsf_below2.py
```

## Recorded Results (Python 3.14.4)

- Normal mode: exit code `0`, wall time `36.75s`, peak RSS `88,044 KiB`.
- Optimized `-O` mode: exit code `0`, wall time `36.41s`, peak RSS `88,012 KiB`.
- Byte-identical stdout across both runs (`cmp` exit code `0`).

## Certified Checks (`1,089,546` exact checks across `113` categories, `0` failures)

1. All exact rational parameter identities (`1 - e^{-h} >= a`, `K = 2^{232}+1`, row margins `1, 6, 7` thousandths, closed-growth absorption `1107/1000, 19215/10000, 5215/10000 <= 247/125`, charge mass `21899/6450 <= 153/43`, Fubini density positivity and mass `1 - 2873383/214976350000 < 1`, update & rounding constants, and `A + 2 delta <= R < 2`).
2. Binary-tree splitting tests including actual depth period `232`.
3. Complete executable PCSF algorithm tested on `1,256` instances (`729` exhaustive 3-vertex graphs, `440` seeded random instances, `65` structured adversarial graphs, `14` balanced `cp1 = cp2` and star-chain instances, `1` 10,001-vertex size-crossover instance, and `7` layered Konemann-family examples up to `676` vertices / `750` edges), checking `OPT <= ALG <= (19999/10000) OPT` and every internal lemma invariant (`18,118` partial comparisons, `2,001` adaptive runs, `1,726` queries).
