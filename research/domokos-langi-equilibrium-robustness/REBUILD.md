# Build the paper from the source archive

Extract the source archive and run LuaLaTeX with BibTeX from that directory.

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error domokos-langi-equilibrium-robustness.tex
```

The archive includes the manuscript, verified bibliography and generated template inputs. The separate replay archive contains the verification code, expected outputs and SHA-256 manifest.
