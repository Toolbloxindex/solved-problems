# Verification Replay Record

## Environment & Entry Point

- Entry point: `bash verify/replay.sh`
- Requirements: Python 3.10+ standard library only (zero floating-point operations, zero external solvers, `ulimit -v 1600000`)
- Bundle size: `~4.3 MB` total (`19` certificate tables + two independent exact-arithmetic verifiers)

## Stages Executed by `bash verify/replay.sh`

1. **Primary exact integer/rational certificate suite (`verify/certificate/verify.py`):**
   - Observed replay: exit `0`, `45.5 s` (Striker R3: `48.93 s`), certifying all `19` tables (`g2short`, `g2cap`, `g2`, `g2tight`, `g3`, `g3cap`, `mix2`, `mix3`, `d3` to `d8`, `m3`, `m4`, `m5`, `m7`, `trade`).
2. **Independent clean-room blind verifier (`verify/verify_sidon_blind.py`):**
   - Zero shared code with `verify/certificate/verify.py`, zero floats.
   - Observed replay: exit `0`, `159.7 s`, `27.4 MiB` VmHWM, matching all `10` rational `q` values, all `C_g^mix` (`g = 2..8`), `trade.json`, and non-circularity of `g2cap`/`g2short` identically.

## SHA-256 Digests

| File | SHA-256 |
| :-- | :-- |
| `paper.pdf` | `be085381fdb013d821bba745bbfe9821d01b76b4ee493be6ad9262f834ad254c` |
| `verify/verify_sidon_blind.py` | `c0786f77bf977923a6887cfc65324ae3a1083f5011f463ae18519fc96bbb0ff0` |
| `verify/certificate/d3.json` | `ae557729fa16da0755cc2e2883dd5ef5abca3c7cbbf4df3b8a5a07ff19d84d64` |
| `verify/certificate/d4.json` | `3b5a484a5357e53913968f7f8fed6384286192606fa8c0f7a80c89e8c7ce4761` |
| `verify/certificate/d5.json` | `fed7f5abf274c7c044dbd5d828327c300460d04d76d80008c301155618a15372` |
| `verify/certificate/d6.json` | `e5d1af2c3e3bebe610a27e8d2412544617e18e48e875fd7665faf205fadd633e` |
| `verify/certificate/d7.json` | `25e612c7dca3c7c0789ea1a6840860b7ac29ab1daa20de4d1699b2f993b9ff07` |
| `verify/certificate/d8.json` | `bf714ba172c4c96be8ff3cdcc5779719d0075d2824a419b68de5dba59b23ae13` |
| `verify/certificate/g2.txt` | `006a5712bb5f9e0ac4d7665ffc9b6fe23af85f7b4804c80e89169b050b36d02c` |
| `verify/certificate/g2cap.txt` | `abbe482efe851e9f0e1405479b38251fbb56d7be0beb2efa8ca6adb9113e5e5b` |
| `verify/certificate/g2short.txt` | `32b7c8caa497ad5a0e2478c8dda290d7a04818de993bc773171e2b7ea9d96ad2` |
| `verify/certificate/g2tight.txt` | `6d7b47f60c1466e7b89143dba00b7549abc10a9234ac5ff5355592cd68b3d92a` |
| `verify/certificate/g3.txt` | `6af64891f947e2fe8c2366e82e3b9509235791ff9b2dc5ec62a141ce6aa3f619` |
| `verify/certificate/g3cap.txt` | `8a43e252fd54535d3d5243e5ee08d33b80fd33ffe1961e465fd6005a3781f447` |
| `verify/certificate/m3.json` | `f82b6fdec3b245014da6d70d4f94b8cde92fe94eb2aa0298af31a8cdf6c1c2b5` |
| `verify/certificate/m4.json` | `3859ffe98582764d2b72fcfd37188b0b4922db6ca37358d0441f99d266bbd7a4` |
| `verify/certificate/m5.json` | `614c6681a3489596d987ad3748872e63009bf9faba95ffa838de8e86f840b7cc` |
| `verify/certificate/m7.json` | `420bc5784b8904370fe43f7c4dd0f7540dd4f31d30e5c70535f7eb175714fa95` |
| `verify/certificate/mix2.txt` | `be214b40dcb234a3bd981801293743047f5b6cbe447d48a1209e6f7ab83f4846` |
| `verify/certificate/mix3.txt` | `3bec5560b93cc3504e17da173bb12b38706a2d0dfb8f9e98fead9f2165541136` |
| `verify/certificate/replay.sh` | `1a17bce35bc1507519e4e0d852e37b3d2cb7d44b5e7bdb535c3077b6446e0b33` |
| `verify/certificate/trade.json` | `128d2b95482f5e88b6ab8b68a71a551923b5f7ad959070b2b51ed9a71d5cc02d` |
| `verify/certificate/verify.py` | `f9ed500259519f98e1ab07fb6053d60c02177c127f08979d073501b71bcd7583` |
