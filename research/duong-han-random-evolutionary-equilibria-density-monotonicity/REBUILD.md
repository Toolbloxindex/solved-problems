# Rebuild the paper

Unpack the source archive. It includes the LaTeX article, generated template settings and verified bibliography. Run:

```sh
TEXMFCACHE="$PWD" TEXMFVAR="$PWD" nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error duong-han-random-evolutionary-equilibria-density-monotonicity.tex
```

The separate replay archive contains the Lean modules, exact integer and rational replays, and a SHA-256 manifest. The paper gives the hash of that archive.
