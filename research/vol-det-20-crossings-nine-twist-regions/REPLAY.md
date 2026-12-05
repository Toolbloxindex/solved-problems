# Certificate replay

Extract the source archive and run from its root:

```sh
sha256sum -c SHA256SUMS
bash code/replay.sh
```

The replay uses Bash, Python 3 (standard library), and an assertion-enabled C++20 compiler. The author and reviewer used Python 3.14.4 and g++ 15.2.0. Both sweeps should report 117,401,428 locally admissible labeled placements and 41,940,381 strict comparisons for odd determinants, with an empty residual file and a modular normalized gap of at least 0.083687821. The author's replay took about 65 seconds on the recorded environment.

For the additional AI review checks run `bash redteam-1/recheck.sh` and `nice -n 10 python3 redteam-1/spot.py`. The latter reconstructs selected expanded diagrams and checks literal region degrees, parity and determinant. The former regenerates its own rational volume bounds. The written reduction and the imported results of Adams, Stoimenow and Tutte are part of the proof and outside the executable check.

The campaign's own first internal edition is dated 5 December 2026, revision `43610997180bbc2ab7088e8f4c442bc39e65fa6b`. This is the first public edition of that result. The public metadata records the exact result and independent-review SHA-256 pins.
