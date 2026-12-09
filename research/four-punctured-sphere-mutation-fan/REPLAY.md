# Exact arithmetic replay

Use Python 3.14.4 and run from the root of the extracted replay archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_sphere_limits.py > sphere-output.txt
cmp sphere-output.txt data/sphere-limit-check.txt
nice -n 10 python3 -I -B code/redteam_sphere.py > independent-output.txt
cmp independent-output.txt data/sphere-independent-check.txt
```

The first computation checks 12 parity rows, both chart maps, the three sector joins, and 84 primitive shear checks. The independent computation closes the labelled mutation orbit at 270 cyclic matrices, tests 184 closed slopes and 2,944 tagged-arc rows, and checks sign coherence on 359,808 cone and mutation-word pairs through depth four. The inputs are defined in the two Python programs and the expected plain-text outputs are in `data/`. The written proof supplies the conclusions for all real directions and all scattering orders.

The article was developed and independently reviewed in separate OpenAI Codex (GPT-6) sessions on 8 December 2026. A separate Codex session prepared the publication. Human specialist review and Lean kernel verification are pending.
