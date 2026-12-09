# Exact-arithmetic replay

Extract the replay archive and run from its root. The programs use the Python 3.14.4 standard library. The files are covered by the included SHA-256 manifest.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -I -B code/check_integer.py > integer.json
cmp integer.json data/integer_certificate.json
nice -n 10 python3 -E -s -B code/certify.py data/candidate-100.json > rational.json
cmp rational.json data/rational_certificate.json
nice -n 10 python3 -E -s -B code/certify_latent.py > latent.json
cmp latent.json data/latent_certificate.json
nice -n 10 python3 -I -B code/redteam_1.py
```

The integer and rational replays check the channel inequalities and marginal identities. The independent program transcribes the two sources directly and checks the signs via a separate covariance calculation. It also recomputes the directed entropy floor and checks the simulator for the earlier Pauwels, Gisin and Renner source. The written proof received independent AI review. Human specialist review and Lean formalization remain pending.
