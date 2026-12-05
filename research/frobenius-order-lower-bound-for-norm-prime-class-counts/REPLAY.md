# Finite checks

The proof is deductive. These exact checks exercise the local residues, the Selberg weights, the group action and finite examples. Python 3.14.4, standard library only. Run from the unpacked supporting archive.

```sh
sha256sum -c SHA256SUMS
nice -n 10 python3 -E -s -B stage-2/growing-cap-check.py > growing-cap.replay
cmp stage-2/growing-cap-check.log growing-cap.replay
nice -n 10 python3 -I -B stage-2/sanity.py > sanity.replay
sed '/^wall=/d' stage-2/sanity.log > sanity.expected
cmp sanity.expected sanity.replay
nice -n 10 python3 -I -B redteam-2/independent.py > independent.replay
cmp redteam-2/independent.log independent.replay
```
