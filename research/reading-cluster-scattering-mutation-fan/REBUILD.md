# Rebuild the paper

Extract the source archive. In its root directory run:

```sh
nice -n 10 latexmk -lualatex -interaction=nonstopmode -halt-on-error reading-cluster-scattering-mutation-fan.tex
```

The source archive includes the article, the checked bibliography and generated template inputs. Use LuaLaTeX, TikZ and BibTeX.
