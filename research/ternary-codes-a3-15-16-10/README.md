# Two upper bounds for unrestricted ternary codes at distance ten

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 2.0 (16 December 2026; DOI [10.5281/zenodo.25260744](https://doi.org/10.5281/zenodo.25260744); concept DOI [10.5281/zenodo.25258394](https://doi.org/10.5281/zenodo.25258394))
**Canonical research page:** [www.tomdco.com/research/ternary-codes-a3-15-16-10](https://www.tomdco.com/research/ternary-codes-a3-15-16-10)

## Summary

Proves strict certified upper-bound improvements in Brouwer's unrestricted ternary code table: A_3(15, 10) <= 37 (down from 39) and A_3(16, 10) <= 111 (down from 114, strictly improving the Gijswijt-Schrijver-Tanaka SDP bound), using a centered simplex integral Gram matrix, real and mod-3 rank obstructions, and an exhaustive integer clique search, together with matching Delsarte LP primal/dual certificates and a 9-erasure decoding error bound.

## Files

- `paper.pdf`: Compiled AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_qecc_codes.py`: Standalone exact Python 3 verification script (standard library only).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_qecc_codes.py
```

## Disclosure

AI-assisted mathematical reasoning with independent cross-family adversarial audit and standalone exact Python verification. Independent human specialist peer review and formalization in a proof assistant remain pending, and the author takes full responsibility for the content as published.
