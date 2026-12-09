# Exact arithmetic replay

Run from the root of the extracted replay archive with Python 3.14.4.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/probe.py | cmp - data/controls.json
nice -n 10 python3 -I -B code/redteam_1.py
```

The first program checks rational steady states and Jacobians, computes Sturm counts and Sylvester determinants, and compares its result with the included JSON. The independent program checks an exceptional flux with three degenerate equilibria, two regular fluxes with six nondegenerate equilibria at one class level, and 77 sharpness witnesses for species counts from two through twelve. The witnesses use rational arithmetic. The sign brackets and degree certify exact root counts. The archived text records the checks from the release run. The analytic proofs in the paper establish the general statements.
