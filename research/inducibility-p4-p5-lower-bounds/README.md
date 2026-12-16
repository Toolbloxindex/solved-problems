# Improved Lower Bounds, Extension Rigidity, and an Order-Eight Obstruction for Path Inducibility

**Author:** Tomás Correia (Independent researcher; [www.tomdco.com](https://www.tomdco.com); ORCID: [0009-0002-4052-0142](https://orcid.org/0009-0002-4052-0142); `research@tomdco.com`)
**Edition:** Version 1.0 (16 December 2026; DOI [10.5281/zenodo.25266580](https://doi.org/10.5281/zenodo.25266580); concept DOI [10.5281/zenodo.25266579](https://doi.org/10.5281/zenodo.25266579))
**Canonical research page:** [www.tomdco.com/research/inducibility-p4-p5-lower-bounds](https://www.tomdco.com/research/inducibility-p4-p5-lower-bounds)

## Summary

Establishes five exact, zero-float results for the classical Pippenger-Golumbic graph inducibility problem on four-vertex and five-vertex paths:

- **New lower bound for $I(P_4)$ (sole unresolved 4-vertex graph):** iterated weighted substitution on an explicit 44-vertex template proves $I(P_4) \ge 25190456036574818404698 / 124998361255281426918637 \approx 0.2015262903$, beating Kielak's $6600/32767 \approx 0.2014221625$ by more than $1.041 \times 10^{-4}$ (both a 2-weight $29{:}22$ specialization $75931267536/376784782283$ and a non-iterated empty-diagonal step graphon $12595228018287409202349/62500000000000000000000$ already clear $+10^{-4}$).
- **New lower bound for $I(P_5) = I(\mathrm{house})$:** a hand count in the balanced iterated Johnson graph $J(6, 3)$ proves $I(P_5) = I(\mathrm{house}) \ge 720/7619 \approx 0.0945005906$, beating Even-Zohar and Linial's $1968/20995$ by $6432/8418995 > 7.63 \times 10^{-4}$.
- **Single-vertex extension rigidity of Kielak's 32-vertex graph:** an exhaustive exact scan over all $2^{32}$ possible neighbourhoods proves every new vertex lies in at most $1100$ induced $P_4$ copies, with equality attained solely by the $64$ clone neighbourhoods, so adjoining one extra part of arbitrary weight strictly lowers the iterated density.
- **Exact order-eight flag-algebra upper bound and primal obstruction:** certifies an exact integer order-eight upper bound $5117/25000 = 0.20468$ alongside an exact feasible positive probability law on all $6178$ eight-vertex complement orbits at $4087/20000 = 0.20435$ passing all $86$ flag-algebra PSD moment blocks, $46$ one-root stationarity equations, $572$ conditional edge-flip inequalities, and $33$ edge-flip-weighted PSD moment matrices (certified by exact integer Schur complements), proving this order-eight relaxation cannot reach published nine-vertex upper bounds.

## Files

- `paper.pdf`: Compiled 8-page AMS journal (`amsart`) preprint PDF.
- `paper.tex`: Complete LaTeX source matching our unified monochrome `amsart` house standard.
- `verify_inducibility_p4.py`: Standalone zero-float exact Python 3 verifier (standard library only; SHA-256 `5ace73135dfc11592a281db419a0418fa3454e1d59c09da4e69bb41ac882d7a9`; `64,643` exact checks, `0` failures, `~31s`, peak RSS `75 MiB`, enforcing `RLIMIT_AS = 235,000,000` bytes).
- `REPLAY.md`: Reproducibility commands for exact verification and PDF compilation.

## Verification

```bash
python3 -I -B verify_inducibility_p4.py
python3 -I -B -O verify_inducibility_p4.py
```

## Disclosure

AI mathematical reasoning tools assisted with proof discovery, independent two-family adversarial auditing, exposition, and exact verification scripting. Independent human specialist peer review remains pending, and the author takes full responsibility for the content as published.
