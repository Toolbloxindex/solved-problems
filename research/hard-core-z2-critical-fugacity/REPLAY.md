# Exact Integer Verification Replay

This directory contains the standalone, zero-floating-point verification suite for **Improved Uniqueness and Phase-Coexistence Bounds for the Hard-Core Lattice Gas on the Square Lattice** (`hard-core-z2-critical-fugacity`).

## Requirements

* Python 3.10 or newer (standard library only: `int`, `fractions.Fraction`, `math.isqrt`, `array`, `bisect`, `lzma`, `hashlib`, `multiprocessing`, `ast`, `pathlib`)
* POSIX shell (`bash`)
* Under 1.1 GiB RAM and roughly 5 minutes of CPU time (both independent verifiers combined)

## Replay Command

Run from the root of this release directory:

```bash
bash verify/replay.sh
```

## What `verify/replay.sh` Checks

1. **Static AST zero-float and hygiene gate:** Parses all five Python modules (`verify/certificate/{words,boxes,low,high}.py` and `verify/verify_hardcore_z2_blind.py`) with Python's `ast` module and asserts zero `float` literals, zero `float` references, zero em dashes, zero three-consecutive-hyphen sequences, and zero scratch paths.
2. **Primary exact integer certificates (`verify/certificate/`):**
   * `boxes.py`: verifies the small-box Dobrushin-Shlosman obstruction `(floor(1000 B_4), floor(1000 B_5)) = (2632, 2352)` at `lambda = 11/4 = 2.75`.
   * `low.py` + `words.py`: decompresses `lower.xz` (`85,212` bytes, decompressed SHA-256 `d5601ad6e720472d0424d5febe7e565845686cfad6d5c3aff319ab42118c579c`) and `upper.xz` (`9,303,560` bytes, decompressed SHA-256 `ac674589c1e5ac78cce3405074605477f80c81535a74b70cf99f40a852018fd8`), reconstructs the signed 10-line (depth 13) and 13-line (depth 19) envelopes, builds the unordered-quotiented Weitz deletion automata (`3,908` types / `9,262` edges and `344,592` types / `830,464` edges), and certifies all `92,620` depth-13 (`max ratio 998,549,278 < 999,900,000`) and `10,796,032` depth-19 (`max ratio 999,807,279 < 999,900,000`) continuous envelope inequalities across `0 <= lambda <= 139/50 = 2.780`.
   * `high.py`: builds the 40-edge dual-return automaton (`1,963,719` states / `2,993,307` transitions), certifies the 64-step Collatz-Wielandt integer vector (`max_i ceil((B_* v)_i / v_i) = 1,073,712,447 < 2^30`), and checks the fourth-power margin (`229 D_*^4 - 40 R_*^4 = 122,475,057,937,619,800,758,198,842,017,104`) and tail `< 1/3` across `lambda >= 189/40 = 4.725`.
3. **Independent clean-room zero-shared-code verifier (`verify/verify_hardcore_z2_blind.py`):** Re-implements every rational logarithm check (`198` pairs), signed-slope concavity check (`1,000` points), deletion automaton, envelope maximization (`92,620 + 10,796,032` tests), geometric cut and diamond-boundary enlargement test (`280` finite cuts including `116` touching `dD_n`), 40-edge contour automaton, and 64-step Collatz-Wielandt verification from scratch with zero shared code.

## File Integrity (SHA-256)

* `paper.pdf`: `1cac7ccb403eed841ab12bdca401837ee86a452b426403fe96674560d7c61af4`
* `verify/replay.sh`: `eefa87bca6e23b2fe2d98818bb54dc07583bb3a832e00e471a38531e3d4e01c0`
* `verify/verify_hardcore_z2_blind.py`: `2c88f9ec9b0b9dcca44770ad54740f1cad508b548b93e1c70a0591cfe11265e0`
* `verify/certificate/boxes.py`: `432d70b95efc2272913dffb823916f1c9c56a55b955ab93f4680d8a4a4c1e9b1`
* `verify/certificate/high.py`: `e35ee60fe9cb643fc7a2a9a2b8e49b8f5b53aaaecc0c743873c879523e1899f3`
* `verify/certificate/low.py`: `048732d0f0a350294f16c1ac284d52d8bed3198ffe44dd0982428067b77efdb1`
* `verify/certificate/words.py`: `5c9164d1e279a0e24b0120cae0ea056f89736f7a3050204bf3f4a5408d98ff91`
* `verify/certificate/lower.xz`: `5d43367960d0d482d30a34c6f4f773415c3bb682ba1a7ae17dacb0716234fcbe`
* `verify/certificate/upper.xz`: `3587e102af005669bbb24a9dbb23997a141fe49598d5ec0455a9b56573a5d793`
