# Exact-Arithmetic Replay Log: `as-appt-spectral-thresholds`

- **Verifier:** `verify_as_appt.py`
- **SHA-256 (`verify_as_appt.py`):** `a9383459820b8e56d466b9d49b131a0138b9c42596f9138d2806226332e3ab9d`
- **SHA-256 (`paper.pdf`):** `e21829064f81da42064901604143ddb524bc17ffb8310797357e237bb575c9ff`
- **Imports:** `fractions`, `itertools`, `math` (Python standard library only)
- **AST audit:** `0` floating-point/complex literals, `0` `ast.Div` nodes, `0` `ast.Assert` nodes

## Isolated Replay Commands

```bash
unset PYTHONPATH
prlimit --as=235000000:235000000 python3 -I -B verify_as_appt.py > out_normal.txt
prlimit --as=235000000:235000000 python3 -I -B -O verify_as_appt.py > out_opt.txt
cmp out_normal.txt out_opt.txt
sha256sum out_normal.txt
```

## Verified Output (1,570 bytes, byte-identical in normal and `-O` modes)

- **SHA-256 (`stdout`):** `218b35fd2ca27e108989fb721a9ab28c768117fdd1648cd5e78f047766510f74`
- **Runtime / Peak RSS:** `14.62 s` normal / `16.21 s` `-O`, `17,556 KiB` peak RSS under `235 MB` `RLIMIT_AS`

```text
minor enumeration 99 279 525 983 1519 2383 3321
full m4 496 equality instances 210
polynomial identities passed
witness Gram and swap checks 154 boundary LDL checks 18
d 380 winner 148 H [-1508864, 459392, 962304, -309280, 14112] transformed [1322560, 4696992, 5096448, 1252224, -455680]
largest subdivision denominator 16
d 390 winner 154 H [-1550848, 472192, 986880, -334496, 14688] transformed [905984, 2572320, 1050624, -2150016, -1519616]
largest subdivision denominator 16
d 400 winner 161 H [-1593856, 485312, 1011072, -361472, 15360] transformed [446144, 235456, -3383232, -5865408, -2677504]
largest subdivision denominator 8
m 4 elementary crossover 14 finite n 30 initial 99 retained 8 5 3 1 0
m 5 elementary crossover 19 finite n 47 initial 279 retained 61 11 9 7 10 2 1 0
m 6 elementary crossover 23 finite n 68 initial 525 retained 131 16 51 63 41 25 13 60 8 4 4 3 2 1 0
m 7 elementary crossover 27 finite n 93 initial 983 retained 409 73 36 194 76 21 23 11 7 5 3 2 2 1 1 0
m 8 elementary crossover 31 finite n 122 initial 1519 retained 757 43 40 56 103 110 460 447 145 378 236 123 16 7 6 4 3 3 2 1 1 0
m 9 elementary crossover 35 finite n 155 initial 2383 retained 1468 61 85 426 299 655 318 99 861 504 236 162 151 129 65 25 19 15 10 17 8 10 6 5 3 2 1 0
m 10 all four exterior sections passed
m 10 elementary crossover 40 finite n 192 initial 3321 retained 2294 76 91 518 82 88 269 494 571 467 569 395 734 317 317 222 135 92 107 100 89 82 102 101 135 75 73 109 110 110 111 111 111 111 112 111 110 111 111 111 112 113 113 114 114 115 115 13 9 8 8 7 6
PASS
```
