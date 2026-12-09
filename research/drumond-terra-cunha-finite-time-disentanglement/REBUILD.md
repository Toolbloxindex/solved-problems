# Rebuild the paper

Extract the source archive into a fresh directory. From that directory run:

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error drumond-terra-cunha-finite-time-disentanglement.tex
```

The archive contains the manuscript, verified bibliography, and generated template inputs. Use LuaLaTeX, BibTeX, and Latin Modern fonts. For the finite examples and Lean checks, extract the companion replay archive and follow `REPLAY.md`.
